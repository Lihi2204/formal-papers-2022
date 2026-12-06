/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikashkali Midya, "Topological directed
   amplification", arXiv:2206.11879 (v1), https://arxiv.org/abs/2206.11879, DOI:
   https://doi.org/10.1103/PhysRevA.106.053513. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11879.Defs
public import PaperLib.Analysis.Fredholm.ToeplitzIndex
public import PaperLib.Analysis.Matrix.SchurTriangular
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import PaperLib.Analysis.Toeplitz.Tridiagonal
import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Topological Hatano--Nelson Lattice (`arXiv:2206.11879v1`, Section II)

Formalization of Section II of Bikashkali Midya, *Topological directed amplification*
(`arXiv:2206.11879v1`, Physical Review A 106, 053513, 2022), proved under standard Lean axioms:

1. **Self-commutator and nonnormality**: exact boundary commutator
   `[H_g, H_g†] = 2 sinh(2g) diag(1, 0, ..., 0, -1)` for `2 ≤ N`, yielding
   `IsStarNormal H_g ↔ g = 0` for `2 ≤ N` (and universal normality for `N ≤ 1`).
2. **Nonunitary gauge similarity**: exact diagonal similarity `H_g S = S H_0` with
   `S_{ii} = e^{-g(i+1)}`, invertibility `S⁻¹ = S(-g)`, and failure of unitarity for `1 ≤ N`,
   `g ≠ 0`.
3. **OBC spectrum, eigenvectors, skin localization, and non-orthogonality**: exact characteristic
   polynomial, complex spectrum `σ^{OBC}`, right eigenvectors `φ_{i,l} = e^{-g(i+1)} sin(...)`,
   exponential skin bound `‖φ_{i,l}‖ ≤ e^{-g(i+1)}`, orthogonality at `g = 0`, and strict
   non-orthogonality `⟨φ_0, φ_1⟩ ≠ 0` for `2 ≤ N`, `g ≠ 0`.
4. **PBC spectral curve, winding number, and semi-infinite Toeplitz index**: periodicity and
   ellipse equation of `σ^{PBC}(k)` (degenerating to `[-2 - iγ, 2 - iγ]` at `g = 0`), interior
   membership `σ^{OBC} ⊆ pbcEllipseInterior g γ`, topological winding `W = +1` for `g > 0`
   (`W = 0` for `g = 0` outside the segment), Gohberg--Krein Fredholmness and index
   `ind (H_g - z I) = +1` on `TauCeti.HardySpace`, and the Section II sign discrepancy witness
   `ind (H_g - z I) = 1 ≠ -1 = -W(z)`.

## Source correspondence

- `manuscript.tex` (`arXiv:2206.11879v1`, Section II):
  - Eq. & commutator: `hatanoNelson_commutator_conjTranspose`,
    `hatanoNelson_selfCommutator`, `isStarNormal_hatanoNelson_iff`.
  - Gauge similarity & OBC spectrum/eigenvectors: `hatanoNelson_mul_gaugeMatrix`,
    `not_mem_unitaryGroup_gaugeMatrix_of_ne_zero`, `charpoly_hatanoNelson`,
    `spectrum_hatanoNelson`, `hatanoNelson_mulVec_obcEigenvector`,
    `norm_obcEigenvector_apply_le`, `dotProduct_star_obcEigenvector_zero`,
    `dotProduct_star_obcEigenvector_ne_zero`.
  - Eq., PBC ellipse & Toeplitz index: `pbcCurve_mem_ellipse`,
    `range_pbcCurve_of_zero`, `obcEigenvalue_mem_pbcEllipseInterior`,
    `windingNumber_pbcCurve_of_mem_interior`, `windingNumber_pbcCurve_zero`,
    `index_hatanoToeplitz_sub_of_pos`, `index_hatanoToeplitz_of_pos`.

## Formalization Notes

- In `manuscript.tex` (`arXiv:2206.11879v1`), Section II asserts both `W = +1` (for the
  counterclockwise Bloch dispersion `σ^{PBC}(k) = 2 cos(k - i g) - i γ`, `g > 0`) and
  `ind H_g = -W`. Under the Toeplitz convention `T_{m,n} = a_{m-n}` matching `Eq-1`
  (`hatanoToeplitz`), `ind(T_a - z I) = +1` for `g > 0` and any `z ∈ pbcEllipseInterior g γ`
  (including `z ∈ σ^{OBC}` and `z = 0` when `|γ| < 2 sinh g`). Witnessed by
  `erratum_ind_eq_neg_winding_false` and `erratum_ind_hatanoToeplitz_zero_ne_neg_winding`.
-/

public section

noncomputable section

open Matrix
open scoped Real

namespace Papers.arxiv_2206_11879

/-! ### 1. Self-Commutator and Nonnormality -/

private lemma tridiagToeplitz_apply_eq_ite {n : ℕ} {R : Type*} [CommRing R]
    (σ₁ δ τ₁ : R) (i j : Fin n) :
    Matrix.tridiagToeplitz n σ₁ δ τ₁ i j =
      (if j.1 + 1 = i.1 then σ₁ else 0) +
        (if i = j then δ else 0) +
        (if i.1 + 1 = j.1 then τ₁ else 0) := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hne : i ≠ j := Fin.ne_of_lt hlt
    have hlo : ¬ j.1 + 1 = i.1 := by omega
    by_cases hup : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_upper σ₁ δ τ₁ hup]
      simp [hne, hlo, hup]
    · rw [Matrix.tridiagToeplitz_apply_of_dist_gt σ₁ δ τ₁ (Or.inl (by omega))]
      simp [hne, hlo, hup]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp
  · have hne : i ≠ j := Fin.ne_of_gt hgt
    have hup : ¬ i.1 + 1 = j.1 := by omega
    by_cases hlo : j.1 + 1 = i.1
    · rw [Matrix.tridiagToeplitz_apply_lower σ₁ δ τ₁ hlo]
      simp [hne, hlo, hup]
    · rw [Matrix.tridiagToeplitz_apply_of_dist_gt σ₁ δ τ₁ (Or.inr (by omega))]
      simp [hne, hlo, hup]

private lemma tridiagToeplitz_mul_apply {n : ℕ} {R : Type*} [CommRing R]
    (σ₁ δ τ₁ : R) (B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.tridiagToeplitz n σ₁ δ τ₁ * B) i j =
      (if h : 0 < i.1 then σ₁ * B ⟨i.1 - 1, by omega⟩ j else 0) +
        δ * B i j +
        (if h : i.1 + 1 < n then τ₁ * B ⟨i.1 + 1, h⟩ j else 0) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      Matrix.tridiagToeplitz n σ₁ δ τ₁ i k * B k j =
        (if k.1 + 1 = i.1 then σ₁ * B k j else 0) +
          (if i = k then δ * B k j else 0) +
          (if i.1 + 1 = k.1 then τ₁ * B k j else 0) := by
    intro k
    rw [tridiagToeplitz_apply_eq_ite]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, if k.1 + 1 = i.1 then σ₁ * B k j else 0) =
      if h : 0 < i.1 then σ₁ * B ⟨i.1 - 1, by omega⟩ j else 0 := by
    by_cases h : 0 < i.1
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single_of_mem (⟨i.1 - 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
      · split_ifs with hc
        · rfl
        · exfalso; dsimp only at hc; omega
      · intro k _ hk
        split_ifs with hc
        · exfalso; apply hk; apply Fin.ext; dsimp only; omega
        · rfl
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hc
      · exfalso; omega
      · rfl
  have h2 : (∑ k : Fin n, if i = k then δ * B k j else 0) = δ * B i j := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [↓reduceIte]
    · intro k _ hk
      split_ifs with hc
      · exact False.elim (hk hc.symm)
      · rfl
  have h3 : (∑ k : Fin n, if i.1 + 1 = k.1 then τ₁ * B k j else 0) =
      if h : i.1 + 1 < n then τ₁ * B ⟨i.1 + 1, h⟩ j else 0 := by
    by_cases h : i.1 + 1 < n
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single_of_mem (⟨i.1 + 1, h⟩ : Fin n) (Finset.mem_univ _)]
      · split_ifs with hc
        · rfl
        · exfalso; dsimp only at hc; omega
      · intro k _ hk
        split_ifs with hc
        · exfalso; apply hk; apply Fin.ext; dsimp only; omega
        · rfl
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.isLt
      split_ifs with hc
      · exfalso; omega
      · rfl
  rw [h1, h2, h3]

private lemma tridiagToeplitz_commutator_apply_ne {n : ℕ} {R : Type*} [CommRing R]
    (a b d : R) {i j : Fin n} (hne : i ≠ j) :
    (Matrix.tridiagToeplitz n a d b * Matrix.tridiagToeplitz n b (-d) a -
      Matrix.tridiagToeplitz n b (-d) a * Matrix.tridiagToeplitz n a d b) i j = 0 := by
  rw [Matrix.sub_apply, tridiagToeplitz_mul_apply, tridiagToeplitz_mul_apply]
  have hAB : ∀ x y : Fin n, Matrix.tridiagToeplitz n b (-d) a x y =
      (if y.1 + 1 = x.1 then b else 0) + (if x = y then -d else 0) +
        (if x.1 + 1 = y.1 then a else 0) := fun x y ↦ tridiagToeplitz_apply_eq_ite b (-d) a x y
  have hBA : ∀ x y : Fin n, Matrix.tridiagToeplitz n a d b x y =
      (if y.1 + 1 = x.1 then a else 0) + (if x = y then d else 0) +
        (if x.1 + 1 = y.1 then b else 0) := fun x y ↦ tridiagToeplitz_apply_eq_ite a d b x y
  simp only [hAB, hBA]
  have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < n
  · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
    split_ifs <;> omega

/-- Exact commutator formula `[H_g, H_g†] = 2 sinh(2g) diag(1, 0, ..., 0, -1)` for `2 ≤ N`. -/
theorem hatanoNelson_commutator_conjTranspose (N : ℕ) (hN : 2 ≤ N) (g γ : ℝ) :
    hatanoNelson N g γ * (hatanoNelson N g γ)ᴴ -
      (hatanoNelson N g γ)ᴴ * hatanoNelson N g γ =
      Matrix.diagonal (fun i : Fin N ↦
        if i.1 = 0 then (2 * Real.sinh (2 * g) : ℂ)
        else if i.1 + 1 = N then (-2 * Real.sinh (2 * g) : ℂ)
        else 0) := by
  have hsinh : (Real.sinh (2 * g) : ℂ) =
      ((Real.exp g : ℂ) ^ 2 - (Real.exp (-g) : ℂ) ^ 2) / 2 := by
    have h1 : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2 : Real.exp (-(2 * g)) = Real.exp (-g) ^ 2 := by
      rw [neg_mul_eq_mul_neg, two_mul, Real.exp_add, sq]
    rw [Real.sinh_eq, h1, h2]
    push_cast
    ring
  have hpos : (2 * Real.sinh (2 * g) : ℂ) =
      (Real.exp g : ℂ) ^ 2 - (Real.exp (-g) : ℂ) ^ 2 := by
    rw [hsinh]
    ring
  have hneg : (-2 * Real.sinh (2 * g) : ℂ) =
      (Real.exp (-g) : ℂ) ^ 2 - (Real.exp g : ℂ) ^ 2 := by
    rw [hsinh]
    ring
  rw [hatanoNelson_conjTranspose, hatanoNelson_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.sub_apply, tridiagToeplitz_mul_apply,
      tridiagToeplitz_mul_apply]
    have hAB : ∀ x y : Fin N,
        Matrix.tridiagToeplitz N (Real.exp g : ℂ) (Complex.I * (γ : ℂ))
          (Real.exp (-g) : ℂ) x y =
          (if y.1 + 1 = x.1 then (Real.exp g : ℂ) else 0) +
            (if x = y then Complex.I * (γ : ℂ) else 0) +
            (if x.1 + 1 = y.1 then (Real.exp (-g) : ℂ) else 0) :=
      fun x y ↦ tridiagToeplitz_apply_eq_ite _ _ _ x y
    have hBA : ∀ x y : Fin N,
        Matrix.tridiagToeplitz N (Real.exp (-g) : ℂ) (-Complex.I * (γ : ℂ))
          (Real.exp g : ℂ) x y =
          (if y.1 + 1 = x.1 then (Real.exp (-g) : ℂ) else 0) +
            (if x = y then -Complex.I * (γ : ℂ) else 0) +
            (if x.1 + 1 = y.1 then (Real.exp g : ℂ) else 0) :=
      fun x y ↦ tridiagToeplitz_apply_eq_ite _ _ _ x y
    simp only [hAB, hBA]
    by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < N
    · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
      have hi0 : i.1 ≠ 0 := by omega
      have hiN : i.1 + 1 ≠ N := by omega
      simp only [hi0, hiN, ↓reduceIte]
      split_ifs <;> first | omega | ring
    · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
      have hi0 : i.1 ≠ 0 := by omega
      have hiN : i.1 + 1 = N := by omega
      simp only [hi0, hiN, ↓reduceIte]
      split_ifs <;> first | omega | (rw [hneg]; ring)
    · simp only [h0, h1, ↓reduceDIte, Fin.ext_iff]
      have hi0 : i.1 = 0 := by omega
      simp only [hi0, ↓reduceIte]
      split_ifs <;> first | contradiction | omega | (rw [hpos]; ring)
    · exfalso; omega
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hdiag : (Complex.I * (γ : ℂ)) = -(-Complex.I * (γ : ℂ)) := by ring
    rw [hdiag]
    exact tridiagToeplitz_commutator_apply_ne (Real.exp (-g) : ℂ) (Real.exp g : ℂ)
      (-Complex.I * (γ : ℂ)) hij

/-- Self-commutator `[H_g†, H_g] = H_g† H_g - H_g H_g†` for `2 ≤ N`. -/
theorem hatanoNelson_selfCommutator (N : ℕ) (hN : 2 ≤ N) (g γ : ℝ) :
    (hatanoNelson N g γ).selfCommutator =
      Matrix.diagonal (fun i : Fin N ↦
        if i.1 = 0 then (-2 * Real.sinh (2 * g) : ℂ)
        else if i.1 + 1 = N then (2 * Real.sinh (2 * g) : ℂ)
        else 0) := by
  rw [Matrix.selfCommutator_def, ← neg_sub (hatanoNelson N g γ * (hatanoNelson N g γ)ᴴ),
    hatanoNelson_commutator_conjTranspose N hN g γ]
  ext i j
  by_cases hij : i = j <;> simp [hij]
  split_ifs <;> ring

/-- For `2 ≤ N`, `H_g` is normal if and only if the nonreciprocity parameter `g` vanishes. -/
theorem isStarNormal_hatanoNelson_iff {N : ℕ} (hN : 2 ≤ N) (g γ : ℝ) :
    IsStarNormal (hatanoNelson N g γ) ↔ g = 0 := by
  rw [← Matrix.selfCommutator_eq_zero_iff_isStarNormal,
    hatanoNelson_selfCommutator N hN g γ]
  constructor
  · intro h
    have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, ↓reduceIte] at h0
    have hsh : ((-2 * Real.sinh (2 * g) : ℝ) : ℂ) = 0 := by
      simpa [Complex.ofReal_mul] using h0
    have hshR : (-2 : ℝ) * Real.sinh (2 * g) = 0 := Complex.ofReal_eq_zero.mp hsh
    have hsh0 : Real.sinh (2 * g) = 0 := by linarith
    rw [Real.sinh_eq_zero] at hsh0
    linarith
  · rintro rfl
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-- For `N ≤ 1`, `hatanoNelson N g γ` is always normal (`Fin N` is subsingleton). -/
theorem isStarNormal_hatanoNelson_of_le_one {N : ℕ} (hN : N ≤ 1) (g γ : ℝ) :
    IsStarNormal (hatanoNelson N g γ) := by
  rw [← Matrix.selfCommutator_eq_zero_iff_isStarNormal, Matrix.selfCommutator_def]
  have hsub : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr hN
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i,
    Finset.sum_eq_single i, mul_comm, sub_self, Matrix.zero_apply]
  · intro k _ hk; exact absurd (Subsingleton.elim k i) hk
  · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk; exact absurd (Subsingleton.elim k i) hk
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### 2. Nonunitary Gauge Similarity -/

/-- Composition law `S(g₁) * S(g₂) = S(g₁ + g₂)` for the gauge diagonal matrix. -/
theorem gaugeMatrix_mul_gaugeMatrix (N : ℕ) (g₁ g₂ : ℝ) :
    gaugeMatrix N g₁ * gaugeMatrix N g₂ = gaugeMatrix N (g₁ + g₂) := by
  rw [gaugeMatrix_def, gaugeMatrix_def, gaugeMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- At `g = 0`, the gauge transformation matrix is the identity. -/
@[simp]
theorem gaugeMatrix_zero (N : ℕ) : gaugeMatrix N 0 = 1 := by
  rw [gaugeMatrix_def]
  simp [Matrix.diagonal_one]

/-- Right inverse `S(g) * S(-g) = 1`. -/
theorem gaugeMatrix_mul_inv (N : ℕ) (g : ℝ) :
    gaugeMatrix N g * gaugeMatrix N (-g) = 1 := by
  rw [gaugeMatrix_mul_gaugeMatrix, add_neg_cancel, gaugeMatrix_zero]

/-- Left inverse `S(-g) * S(g) = 1`. -/
theorem gaugeMatrix_inv_mul (N : ℕ) (g : ℝ) :
    gaugeMatrix N (-g) * gaugeMatrix N g = 1 := by
  rw [gaugeMatrix_mul_gaugeMatrix, neg_add_cancel, gaugeMatrix_zero]

/-- `gaugeMatrix N g` is always invertible. -/
theorem isUnit_gaugeMatrix (N : ℕ) (g : ℝ) : IsUnit (gaugeMatrix N g) :=
  ⟨⟨gaugeMatrix N g, gaugeMatrix N (-g), gaugeMatrix_mul_inv N g, gaugeMatrix_inv_mul N g⟩, rfl⟩

/-- Explicit inverse formula `(gaugeMatrix N g)⁻¹ = gaugeMatrix N (-g)`. -/
@[simp]
theorem gaugeMatrix_inv_eq (N : ℕ) (g : ℝ) :
    (gaugeMatrix N g)⁻¹ = gaugeMatrix N (-g) :=
  Matrix.inv_eq_right_inv (gaugeMatrix_mul_inv N g)

/-- Gauge intertwining `H_g S = S H_0` between the nonnormal and normal Hatano--Nelson
lattices. -/
theorem hatanoNelson_mul_gaugeMatrix (N : ℕ) (g γ : ℝ) :
    hatanoNelson N g γ * gaugeMatrix N g = gaugeMatrix N g * hatanoNelson N 0 γ := by
  ext i j
  rw [gaugeMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases h1 : i.1 + 1 = j.1
    · rw [hatanoNelson_apply_upper g γ h1, hatanoNelson_apply_upper 0 γ h1,
        ← Complex.ofReal_mul, ← Real.exp_add, Real.exp_zero, Complex.ofReal_one, mul_one]
      have hidx : ((j.1 : ℝ) + 1) = ((i.1 : ℝ) + 1) + 1 := by
        exact_mod_cast (by omega : j.1 + 1 = i.1 + 1 + 1)
      rw [hidx]
      congr 2
      ring
    · have hgt1 : i.1 + 1 < j.1 := by omega
      rw [hatanoNelson_apply_of_dist_gt g γ (Or.inl hgt1),
        hatanoNelson_apply_of_dist_gt 0 γ (Or.inl hgt1), zero_mul, mul_zero]
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [hatanoNelson_apply_self, hatanoNelson_apply_self, mul_comm]
  · by_cases h1 : j.1 + 1 = i.1
    · rw [hatanoNelson_apply_lower g γ h1, hatanoNelson_apply_lower 0 γ h1,
        ← Complex.ofReal_mul, ← Real.exp_add, neg_zero, Real.exp_zero, Complex.ofReal_one,
        mul_one]
      have hidx : ((i.1 : ℝ) + 1) = ((j.1 : ℝ) + 1) + 1 := by
        exact_mod_cast (by omega : i.1 + 1 = j.1 + 1 + 1)
      rw [hidx]
      congr 2
      ring
    · have hgt1 : j.1 + 1 < i.1 := by omega
      rw [hatanoNelson_apply_of_dist_gt g γ (Or.inr hgt1),
        hatanoNelson_apply_of_dist_gt 0 γ (Or.inr hgt1), zero_mul, mul_zero]

/-- Similarity conjugation `S⁻¹ H_g S = H_0`. -/
theorem gaugeMatrix_inv_mul_hatanoNelson_mul_gaugeMatrix (N : ℕ) (g γ : ℝ) :
    (gaugeMatrix N g)⁻¹ * hatanoNelson N g γ * gaugeMatrix N g = hatanoNelson N 0 γ := by
  rw [Matrix.mul_assoc, hatanoNelson_mul_gaugeMatrix, ← Matrix.mul_assoc, gaugeMatrix_inv_eq,
    gaugeMatrix_inv_mul, Matrix.one_mul]

/-- For `1 ≤ N`, `gaugeMatrix N g` is unitary if and only if `g = 0`. -/
theorem mem_unitaryGroup_gaugeMatrix_iff {N : ℕ} (hN : 1 ≤ N) (g : ℝ) :
    gaugeMatrix N g ∈ Matrix.unitaryGroup (Fin N) ℂ ↔ g = 0 := by
  constructor
  · intro hU
    have hmul : gaugeMatrix N g * (gaugeMatrix N g)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have hconj : (gaugeMatrix N g)ᴴ = gaugeMatrix N g := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.conjTranspose_apply, gaugeMatrix_apply, ↓reduceIte,
          RCLike.star_def, Complex.conj_ofReal]
      · simp only [Matrix.conjTranspose_apply, gaugeMatrix_apply, hij, Ne.symm hij,
          ↓reduceIte, star_zero]
    rw [hconj, gaugeMatrix_mul_gaugeMatrix] at hmul
    have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M ⟨0, hN⟩ ⟨0, hN⟩) hmul
    simp only [gaugeMatrix_apply, ↓reduceIte, Nat.cast_zero, zero_add, mul_one,
      Matrix.one_apply_eq] at h0
    have hexp : Real.exp (-(g + g)) = 1 := Complex.ofReal_eq_one.mp h0
    rw [Real.exp_eq_one_iff] at hexp
    linarith
  · rintro rfl
    rw [gaugeMatrix_zero]
    exact OneMemClass.one_mem _

/-- For `1 ≤ N` and `g ≠ 0`, the gauge matrix `S(g)` is nonunitary. -/
theorem not_mem_unitaryGroup_gaugeMatrix_of_ne_zero {N : ℕ} (hN : 1 ≤ N) {g : ℝ}
    (hg : g ≠ 0) :
    gaugeMatrix N g ∉ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_gaugeMatrix_iff hN g]
  exact hg

/-! ### 3. OBC Spectrum, Eigenvectors, Skin Localization, and Non-Orthogonality -/

/-- Exact characteristic polynomial of `hatanoNelson N g γ`, independent of `g`. -/
theorem charpoly_hatanoNelson (N : ℕ) (g γ : ℝ) :
    (hatanoNelson N g γ).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (obcEigenvalue N γ j)) := by
  have hs : (1 : ℂ) ^ 2 = (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one,
      one_pow]
  rw [hatanoNelson_def, Matrix.charpoly_tridiagToeplitz_complex N _ _ _ 1 hs]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [obcEigenvalue_def]
  congr 2
  ring

/-- The OBC spectrum of `hatanoNelson N g γ` equals the `N` explicit eigenvalues
`2 cos((j + 1)π / (N + 1)) - iγ`, independent of `g`. -/
theorem spectrum_hatanoNelson (N : ℕ) (g γ : ℝ) :
    spectrum ℂ (hatanoNelson N g γ) = Set.range (obcEigenvalue N γ) := by
  ext z
  rw [Matrix.mem_spectrum_iff_charpoly_eval_eq_zero, charpoly_hatanoNelson, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    true_and, Set.mem_range]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, sub_eq_zero.mpr hj.symm⟩

/-- Relation `φ_g = S φ_0` between nonnormal and Hermitian OBC eigenvectors. -/
theorem obcEigenvector_eq_gaugeMatrix_mulVec (N : ℕ) (g : ℝ) (l : Fin N) :
    obcEigenvector N g l = gaugeMatrix N g *ᵥ obcEigenvector N 0 l := by
  ext i
  rw [gaugeMatrix_def, Matrix.mulVec_diagonal, obcEigenvector_apply, obcEigenvector_apply]
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]

private lemma obcEigenvector_zero_eq_discreteSineMode (N : ℕ) (l i : Fin N) :
    obcEigenvector N 0 l i = (Matrix.discreteSineMode N l i : ℂ) := by
  rw [obcEigenvector_apply, Matrix.discreteSineMode_apply]
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  congr 2
  push_cast
  ring

private lemma hatanoNelson_zero_mulVec_obcEigenvector (N : ℕ) (γ : ℝ) (l : Fin N) :
    hatanoNelson N 0 γ *ᵥ obcEigenvector N 0 l = obcEigenvalue N γ l • obcEigenvector N 0 l := by
  have hmat : hatanoNelson N 0 γ =
      (Matrix.tridiagToeplitz N (1 : ℝ) 0 1).map Complex.ofReal +
        (-Complex.I * (γ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hatanoNelson_def, neg_zero, Real.exp_zero, Complex.ofReal_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.one_apply_ne hij, mul_zero, add_zero]
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · by_cases h1 : i.1 + 1 = j.1
        · simp [Matrix.tridiagToeplitz_apply_upper _ _ _ h1]
        · have hd : i.1 + 1 < j.1 := by omega
          simp [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl hd)]
      · exact absurd (Fin.ext heq) hij
      · by_cases h1 : j.1 + 1 = i.1
        · simp [Matrix.tridiagToeplitz_apply_lower _ _ _ h1]
        · have hd : j.1 + 1 < i.1 := by omega
          simp [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr hd)]
  have hreal : Matrix.tridiagToeplitz N (1 : ℝ) 0 1 *ᵥ Matrix.discreteSineMode N l =
      (2 * Real.cos (((l.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))) •
        Matrix.discreteSineMode N l := by
    rw [Matrix.tridiagToeplitz_symm_eq_smul_one_sub_smul_poissonTridiag,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_poissonTridiag_discreteSineMode, ← Matrix.poissonTridiagEig_def,
      Matrix.poissonTridiagEig_eq_two_sub_two_cos, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have h0 : ((Matrix.tridiagToeplitz N (1 : ℝ) 0 1).map Complex.ofReal) *ᵥ
      obcEigenvector N 0 l =
      ((2 * Real.cos (((l.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) •
        obcEigenvector N 0 l := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      obcEigenvector_zero_eq_discreteSineMode]
    have hsum : (∑ j : Fin N, ((Matrix.tridiagToeplitz N (1 : ℝ) 0 1).map Complex.ofReal) i j *
        obcEigenvector N 0 l j) =
        ((∑ j : Fin N, Matrix.tridiagToeplitz N (1 : ℝ) 0 1 i j *
          Matrix.discreteSineMode N l j : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, obcEigenvector_zero_eq_discreteSineMode, ← Complex.ofReal_mul]
    rw [hsum]
    have hi := congrFun hreal i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, Complex.ofReal_mul]
  rw [hmat, Matrix.add_mulVec, h0, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul,
    obcEigenvalue_def]
  congr 1
  push_cast
  ring

/-- Eigenvalue equation `H_g φ_l = E_l φ_l` for every `N`, `g`, `γ`, and mode `l : Fin N`. -/
theorem hatanoNelson_mulVec_obcEigenvector (N : ℕ) (g γ : ℝ) (l : Fin N) :
    hatanoNelson N g γ *ᵥ obcEigenvector N g l =
      obcEigenvalue N γ l • obcEigenvector N g l := by
  rw [obcEigenvector_eq_gaugeMatrix_mulVec, Matrix.mulVec_mulVec,
    hatanoNelson_mul_gaugeMatrix, ← Matrix.mulVec_mulVec,
    hatanoNelson_zero_mulVec_obcEigenvector, Matrix.mulVec_smul]

/-- Every OBC eigenvector `obcEigenvector N g l` is nonzero. -/
theorem obcEigenvector_ne_zero (N : ℕ) (g : ℝ) (l : Fin N) :
    obcEigenvector N g l ≠ 0 := by
  intro h0
  have hzero : obcEigenvector N 0 l = 0 := by
    have hmul : gaugeMatrix N (-g) *ᵥ obcEigenvector N g l = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rw [obcEigenvector_eq_gaugeMatrix_mulVec, Matrix.mulVec_mulVec, gaugeMatrix_inv_mul,
      Matrix.one_mulVec] at hmul
    exact hmul
  apply Matrix.discreteSineMode_ne_zero N l
  ext i
  have hi : obcEigenvector N 0 l i = 0 := congrFun hzero i
  rw [obcEigenvector_zero_eq_discreteSineMode] at hi
  exact Complex.ofReal_eq_zero.mp hi

/-- Exponential skin-effect envelope bound `‖φ_{i,l}‖ ≤ e^{-g(i+1)}`. -/
theorem norm_obcEigenvector_apply_le (N : ℕ) (g : ℝ) (l i : Fin N) :
    ‖obcEigenvector N g l i‖ ≤ Real.exp (-g * ((i.1 : ℝ) + 1)) := by
  rw [obcEigenvector_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

/-- Monotonicity of the exponential skin envelope toward the left edge for `0 ≤ g`. -/
theorem norm_obcEigenvector_apply_le_of_le {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (l : Fin N)
    {i j : Fin N} (hij : i ≤ j) :
    ‖obcEigenvector N g l j‖ ≤ Real.exp (-g * ((i.1 : ℝ) + 1)) := by
  refine (norm_obcEigenvector_apply_le N g l j).trans (Real.exp_le_exp.mpr ?_)
  have hijR : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
  nlinarith

/-- Distinct OBC eigenvectors of the Hermitian lattice `H_0` are orthogonal. -/
theorem dotProduct_star_obcEigenvector_zero {N : ℕ} (l m : Fin N) (hlm : l ≠ m) :
    star (obcEigenvector N 0 l) ⬝ᵥ obcEigenvector N 0 m = 0 := by
  rw [dotProduct]
  have hsum : (∑ i : Fin N, star (obcEigenvector N 0 l) i * obcEigenvector N 0 m i) =
      ((dotProduct (Matrix.discreteSineMode N l) (Matrix.discreteSineMode N m) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, obcEigenvector_zero_eq_discreteSineMode,
      obcEigenvector_zero_eq_discreteSineMode, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
  rw [hsum, Matrix.dotProduct_discreteSineMode_eq_zero hlm, Complex.ofReal_zero]

/-- Squared Euclidean norm `(N + 1) / 2` of each Hermitian OBC eigenvector
`obcEigenvector N 0 l`. -/
theorem dotProduct_star_obcEigenvector_self (N : ℕ) (l : Fin N) :
    star (obcEigenvector N 0 l) ⬝ᵥ obcEigenvector N 0 l = (((N : ℝ) + 1) / 2 : ℂ) := by
  rw [dotProduct]
  have hsum : (∑ i : Fin N, star (obcEigenvector N 0 l) i * obcEigenvector N 0 l i) =
      ((dotProduct (Matrix.discreteSineMode N l) (Matrix.discreteSineMode N l) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, obcEigenvector_zero_eq_discreteSineMode, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [hsum, Matrix.dotProduct_discreteSineMode_self]
  push_cast
  rfl

/-- For `2 ≤ N` and `g ≠ 0`, the first two OBC skin eigenvectors fail to be orthogonal. -/
theorem dotProduct_star_obcEigenvector_ne_zero {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) :
    star (obcEigenvector N g ⟨0, by omega⟩) ⬝ᵥ obcEigenvector N g ⟨1, by omega⟩ ≠ 0 := by
  let θ : Fin N → ℝ := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)
  let f : Fin N → ℝ := fun i ↦
    Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * Real.sin (θ i) * Real.sin (2 * θ i)
  have hdot : star (obcEigenvector N g ⟨0, by omega⟩) ⬝ᵥ
      obcEigenvector N g ⟨1, by omega⟩ = ((∑ i : Fin N, f i : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, obcEigenvector_apply, obcEigenvector_apply, RCLike.star_def, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    have h0 : (((0 + 1 : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) = θ i := by
      dsimp [θ]; push_cast; ring
    have h1 : (((1 + 1 : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) =
        2 * θ i := by
      dsimp [θ]; push_cast; ring
    rw [h0, h1]
    dsimp [f]
    have hexp : Real.exp (-g * ((i.1 : ℝ) + 1)) * Real.exp (-g * ((i.1 : ℝ) + 1)) =
        Real.exp (-2 * g * ((i.1 : ℝ) + 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-g * ((i.1 : ℝ) + 1)) * Real.sin (θ i) *
          (Real.exp (-g * ((i.1 : ℝ) + 1)) * Real.sin (2 * θ i))
        = (Real.exp (-g * ((i.1 : ℝ) + 1)) * Real.exp (-g * ((i.1 : ℝ) + 1))) *
            Real.sin (θ i) * Real.sin (2 * θ i) := by ring
      _ = Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * Real.sin (θ i) * Real.sin (2 * θ i) := by
          rw [hexp]
  rw [hdot, ne_eq, Complex.ofReal_eq_zero]
  have hθ_rev : ∀ i : Fin N, θ (Fin.rev i) = Real.pi - θ i := by
    intro i
    dsimp [θ]
    have hi : i.1 < N := i.isLt
    have hcast : (((N - (i.1 + 1) + 1 : ℕ) : ℝ)) = (N : ℝ) - (i.1 : ℝ) := by
      rw [show N - (i.1 + 1) + 1 = N - i.1 by omega, Nat.cast_sub hi.le]
    rw [hcast]
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hf_rev : ∀ i : Fin N, f (Fin.rev i) =
      -Real.exp (-2 * g * (((Fin.rev i).1 : ℝ) + 1)) * Real.sin (θ i) * Real.sin (2 * θ i) := by
    intro i
    dsimp [f]
    rw [hθ_rev, Real.sin_pi_sub, mul_sub, Real.sin_two_pi_sub]
    ring
  let A : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 2 * (i.1 + 1) < N + 1)
  let B : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ N + 1 < 2 * (i.1 + 1))
  let M : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 2 * (i.1 + 1) = N + 1)
  have hsplit₁ : ∑ i : Fin N, f i = (∑ i ∈ A, f i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ 2 * (i.1 + 1) < N + 1), f i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  have hsplit₂ :
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ 2 * (i.1 + 1) < N + 1), f i) =
        (∑ i ∈ B, f i) + ∑ i ∈ M, f i := by
    have hB_eq : (Finset.univ.filter (fun i : Fin N ↦ ¬ 2 * (i.1 + 1) < N + 1)).filter
        (fun i : Fin N ↦ N + 1 < 2 * (i.1 + 1)) = B := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]; omega
    have hM_eq : (Finset.univ.filter (fun i : Fin N ↦ ¬ 2 * (i.1 + 1) < N + 1)).filter
        (fun i : Fin N ↦ ¬ N + 1 < 2 * (i.1 + 1)) = M := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M]; omega
    rw [← hB_eq, ← hM_eq, Finset.sum_filter_add_sum_filter_not]
  have hM_zero : ∑ i ∈ M, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M] at hi
    have harg : 2 * θ i = Real.pi := by
      dsimp [θ]
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      have hcast : 2 * (((i.1 + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by exact_mod_cast hi
      field_simp
      nlinarith
    simp [f, harg, Real.sin_pi]
  have hB_map : B = A.map ⟨Fin.rev, Fin.rev_injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, A, B]
    constructor
    · intro hj
      refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      rw [Fin.val_rev]
      have hlt : j.1 < N := j.isLt
      omega
    · rintro ⟨i, hi, rfl⟩
      rw [Fin.val_rev]
      have hlt : i.1 < N := i.isLt
      omega
  have hpair : ∑ i : Fin N, f i = ∑ i ∈ A, (f i + f (Fin.rev i)) := by
    rw [hsplit₁, hsplit₂, hM_zero, add_zero, hB_map, Finset.sum_map, Function.Embedding.coeFn_mk,
      ← Finset.sum_add_distrib]
  rw [hpair]
  have hA_ne : A.Nonempty := ⟨⟨0, by omega⟩, by simp [A]; omega⟩
  have hterm_sign : ∀ i ∈ A,
      0 < Real.sin (θ i) * Real.sin (2 * θ i) ∧
        ((i.1 : ℝ) + 1) < (((Fin.rev i).1 : ℝ) + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hi
    have hθ_pos : 0 < θ i := by dsimp [θ]; positivity
    have h2θ_lt : 2 * θ i < Real.pi := by
      dsimp [θ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hcast : (2 * ((i.1 + 1 : ℕ) : ℝ)) < (N : ℝ) + 1 := by exact_mod_cast hi
      nlinarith [Real.pi_pos]
    have hθ_lt : θ i < Real.pi := by linarith [Real.pi_pos]
    have hs1 : 0 < Real.sin (θ i) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hs2 : 0 < Real.sin (2 * θ i) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2θ_lt
    have hrev_gt : i.1 + 1 < (Fin.rev i).1 + 1 := by
      rw [Fin.val_rev]
      have hlt : i.1 < N := i.isLt
      omega
    exact ⟨mul_pos hs1 hs2, by exact_mod_cast hrev_gt⟩
  have hterm_eq : ∀ i : Fin N, f i + f (Fin.rev i) =
      (Real.exp (-2 * g * ((i.1 : ℝ) + 1)) - Real.exp (-2 * g * (((Fin.rev i).1 : ℝ) + 1))) *
        (Real.sin (θ i) * Real.sin (2 * θ i)) := by
    intro i
    rw [hf_rev i]
    dsimp [f]
    ring
  rcases lt_or_gt_of_ne hg with hg_neg | hg_pos
  · have hpos : 0 < ∑ i ∈ A, -(f i + f (Fin.rev i)) := by
      refine Finset.sum_pos (fun i hi ↦ neg_pos.mpr ?_) hA_ne
      obtain ⟨hsin, hidx⟩ := hterm_sign i hi
      rw [hterm_eq i]
      refine mul_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_exp.mpr ?_)) hsin
      nlinarith
    rw [Finset.sum_neg_distrib] at hpos
    linarith
  · refine ne_of_gt (Finset.sum_pos ?_ hA_ne)
    intro i hi
    obtain ⟨hsin, hidx⟩ := hterm_sign i hi
    rw [hterm_eq i]
    refine mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr ?_)) hsin
    nlinarith

/-! ### 4. PBC Spectral Curve, Winding Number, Toeplitz Index, and Erratum Witness -/

/-- `pbcCurve g γ` is `2π`-periodic in the Bloch wave number `k`. -/
theorem pbcCurve_periodic (g γ : ℝ) : Function.Periodic (pbcCurve g γ) (2 * Real.pi) := by
  intro k
  rw [pbcCurve_eq_re_add_im, pbcCurve_eq_re_add_im, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For `g ≠ 0`, `pbcCurve g γ k` traces the ellipse `(x / (2 cosh g))^2 + ((y + γ) / (2 sinh
g))^2 = 1`. -/
theorem pbcCurve_mem_ellipse {g : ℝ} (hg : g ≠ 0) (γ k : ℝ) :
    ((pbcCurve g γ k).re / (2 * Real.cosh g)) ^ 2 +
      (((pbcCurve g γ k).im + γ) / (2 * Real.sinh g)) ^ 2 = 1 := by
  rw [pbcCurve_re, pbcCurve_im]
  have hch : 2 * Real.cosh g ≠ 0 := by positivity
  have hsh0 : Real.sinh g ≠ 0 := Real.sinh_eq_zero.not.mpr hg
  have hsh : 2 * Real.sinh g ≠ 0 := mul_ne_zero two_ne_zero hsh0
  have h1 : 2 * Real.cosh g * Real.cos k / (2 * Real.cosh g) = Real.cos k := by
    field_simp
  have h2 : (2 * Real.sinh g * Real.sin k - γ + γ) / (2 * Real.sinh g) = Real.sin k := by
    rw [sub_add_cancel]
    field_simp
  rw [h1, h2, Real.cos_sq_add_sin_sq]

/-- For `g = 0`, the PBC spectral curve collapses to the real-shifted line segment
`[-2 - iγ, 2 - iγ]`. -/
theorem range_pbcCurve_of_zero (γ : ℝ) :
    Set.range (pbcCurve 0 γ) = {z : ℂ | z.im = -γ ∧ -2 ≤ z.re ∧ z.re ≤ 2} := by
  ext z
  simp only [Set.mem_range]
  change (∃ k, pbcCurve 0 γ k = z) ↔ z.im = -γ ∧ -2 ≤ z.re ∧ z.re ≤ 2
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨by simp, ?_, ?_⟩
    · rw [pbcCurve_re, Real.cosh_zero, mul_one]
      linarith [Real.neg_one_le_cos k]
    · rw [pbcCurve_re, Real.cosh_zero, mul_one]
      linarith [Real.cos_le_one k]
  · rintro ⟨him, hle1, hle2⟩
    refine ⟨Real.arccos (z.re / 2), ?_⟩
    have hcos : Real.cos (Real.arccos (z.re / 2)) = z.re / 2 :=
      Real.cos_arccos (by linarith) (by linarith)
    apply Complex.ext
    · rw [pbcCurve_re, Real.cosh_zero, mul_one, hcos]
      ring
    · rw [pbcCurve_im, Real.sinh_zero, mul_zero, zero_mul, zero_sub, him]

/-- Every OBC eigenvalue lies strictly inside the PBC spectral ellipse when `g ≠ 0`. -/
theorem obcEigenvalue_mem_pbcEllipseInterior {N : ℕ} {g : ℝ} (hg : g ≠ 0)
    (γ : ℝ) (j : Fin N) :
    obcEigenvalue N γ j ∈ pbcEllipseInterior g γ := by
  rw [mem_pbcEllipseInterior_iff]
  refine ⟨hg, ?_⟩
  let θ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)
  have hre : (obcEigenvalue N γ j).re = 2 * Real.cos θ := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [obcEigenvalue_def, h2, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    dsimp [θ]
    ring
  have him : (obcEigenvalue N γ j).im = -γ := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [obcEigenvalue_def, h2, ← Complex.ofReal_mul, Complex.sub_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, him, neg_add_cancel, zero_div, zero_pow two_ne_zero, add_zero]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hlt : (((j.1 + 1 : ℕ) : ℝ)) < (N : ℝ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ j.isLt
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos
  have hneg_lt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
  have hch_gt : 1 < Real.cosh g := Real.one_lt_cosh.mpr hg
  have hratio_sq : (2 * Real.cos θ / (2 * Real.cosh g)) ^ 2 =
      (Real.cos θ / Real.cosh g) ^ 2 := by
    field_simp
  rw [hratio_sq, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos (Real.cosh_pos g),
    div_lt_one (Real.cosh_pos g), abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_pbcCurve (g γ k : ℝ) :
    HasDerivAt (pbcCurve g γ)
      (((-2 * Real.cosh g * Real.sin k : ℝ) : ℂ) +
        ((2 * Real.sinh g * Real.cos k : ℝ) : ℂ) * Complex.I) k := by
  have heq : pbcCurve g γ = fun t : ℝ ↦
      ((2 * Real.cosh g * Real.cos t : ℝ) : ℂ) +
        ((2 * Real.sinh g * Real.sin t - γ : ℝ) : ℂ) * Complex.I :=
    funext (pbcCurve_eq_re_add_im g γ)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.cosh g * Real.cos t)
      (-2 * Real.cosh g * Real.sin k) k := by
    simpa only [mul_neg, neg_mul] using (Real.hasDerivAt_cos k).const_mul (2 * Real.cosh g)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sinh g * Real.sin t - γ)
      (2 * Real.sinh g * Real.cos k) k :=
    ((Real.hasDerivAt_sin k).const_mul (2 * Real.sinh g)).sub_const γ
  exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)

/-- For `g > 0`, the PBC spectral curve winds positively (`W = +1`) around every interior point
of the PBC spectral ellipse. -/
theorem windingNumber_pbcCurve_of_mem_interior {g γ : ℝ} (hg : 0 < g) {z : ℂ}
    (hz : z ∈ pbcEllipseInterior g γ) :
    TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) z = 1 := by
  rw [mem_pbcEllipseInterior_iff] at hz
  have hsh_pos : 0 < Real.sinh g := Real.sinh_pos_iff.mpr hg
  have hch_pos : 0 < Real.cosh g := Real.cosh_pos g
  let c : ℂ := -Complex.I * (γ : ℂ)
  let R : ℝ := 2 * Real.sinh g
  let r : ℝ := Real.cosh g / Real.sinh g
  let z' : ℂ := ((Real.sinh g / Real.cosh g * z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
  have hr_gt : 1 < r := (one_lt_div hsh_pos).mpr (Real.sinh_lt_cosh g)
  have hr_pos : 0 < r := by linarith
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hz'_re : z'.re = Real.sinh g / Real.cosh g * z.re := by
    simp only [z', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hz'_im : z'.im = z.im := by
    simp only [z', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hc_re0 : c.re = 0 := by
    simp only [c, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_im, mul_zero, sub_self, neg_zero]
  have hc_im0 : c.im = -γ := by
    simp only [c, Complex.neg_im, Complex.mul_im, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, zero_add]
    ring
  have hdist : dist z' c < R := by
    rw [← sq_lt_sq₀ dist_nonneg hR_pos.le, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have hre' : (z' - c).re = Real.sinh g / Real.cosh g * z.re := by
      rw [Complex.sub_re, hz'_re, hc_re0, sub_zero]
    have him' : (z' - c).im = z.im + γ := by
      rw [Complex.sub_im, hz'_im, hc_im0, sub_neg_eq_add]
    rw [hre', him']
    have hsq_eq : (Real.sinh g / Real.cosh g * z.re) * (Real.sinh g / Real.cosh g * z.re) +
        (z.im + γ) * (z.im + γ) =
        R ^ 2 * ((z.re / (2 * Real.cosh g)) ^ 2 + ((z.im + γ) / (2 * Real.sinh g)) ^ 2) := by
      dsimp [R]
      have hsh_ne : Real.sinh g ≠ 0 := hsh_pos.ne'
      have hch_ne : Real.cosh g ≠ 0 := hch_pos.ne'
      field_simp
    rw [hsq_eq]
    nlinarith [hz.2, sq_pos_of_pos hR_pos]
  have hcircle_wind : TauCeti.Contour.windingNumber (circleMap c R) 0 (2 * Real.pi) z' = 1 :=
    TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hdist
  let γ₁ : ℝ → ℂ := pbcCurve g γ
  let γ₂ : ℝ → ℂ := circleMap c R
  let q : ℝ → ℂ := fun t ↦ (γ₁ t - z) / (γ₂ t - z')
  have havoid₂ : ∀ t : ℝ, γ₂ t ≠ z' := fun t ↦
    circleMap_ne_mem_ball (Metric.mem_ball.mpr hdist) t
  have hre_rel : ∀ t : ℝ, (γ₁ t - z).re = r * (γ₂ t - z').re := by
    intro t
    have hc_re : (circleMap c R t).re = R * Real.cos t := by
      have hsub := congrArg Complex.re (circleMap_sub_center c R t)
      rw [Complex.sub_re, circleMap_zero_re, hc_re0, sub_zero] at hsub
      exact hsub
    have hc_re' : (γ₂ t - z').re = 2 * Real.sinh g * Real.cos t -
        Real.sinh g / Real.cosh g * z.re := by
      change (circleMap c R t - z').re = _
      rw [Complex.sub_re, hc_re, hz'_re]
    rw [Complex.sub_re, pbcCurve_re, hc_re']
    dsimp [r]
    have hsh_ne : Real.sinh g ≠ 0 := hsh_pos.ne'
    have hch_ne : Real.cosh g ≠ 0 := hch_pos.ne'
    field_simp
  have him_rel : ∀ t : ℝ, (γ₁ t - z).im = (γ₂ t - z').im := by
    intro t
    have hc_im : (circleMap c R t).im = -γ + R * Real.sin t := by
      have hsub := congrArg Complex.im (circleMap_sub_center c R t)
      rw [Complex.sub_im, circleMap_zero_im, hc_im0] at hsub
      linarith
    rw [Complex.sub_im, pbcCurve_im, Complex.sub_im]
    change 2 * Real.sinh g * Real.sin t - γ - z.im = (circleMap c R t).im - z'.im
    rw [hc_im, hz'_im]
    dsimp [R]
    ring
  have havoid₁ : ∀ t : ℝ, γ₁ t ≠ z := by
    intro t h
    apply havoid₂ t
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h
    apply Complex.ext
    · have hre := congrArg Complex.re h
      rw [Complex.zero_re, hre_rel t] at hre
      exact (mul_eq_zero.mp hre).resolve_left hr_pos.ne'
    · have him := congrArg Complex.im h
      rw [Complex.zero_im, him_rel t] at him
      exact him
  have hq_slit : ∀ t : ℝ, q t ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    left
    dsimp [q]
    rw [Complex.div_re, hre_rel t, him_rel t, ← add_div]
    have hnsq_pos : 0 < Complex.normSq (γ₂ t - z') :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr (havoid₂ t))
    refine div_pos ?_ hnsq_pos
    have hsq_sum : 0 < (γ₂ t - z').re * (γ₂ t - z').re +
        (γ₂ t - z').im * (γ₂ t - z').im := by
      simpa only [Complex.normSq_apply] using hnsq_pos
    nlinarith [mul_self_nonneg (γ₂ t - z').re]
  have hγ₁_diff : ∀ t : ℝ, DifferentiableAt ℝ γ₁ t := fun t ↦
    (hasDerivAt_pbcCurve g γ t).differentiableAt
  have hγ₁_cont : Continuous γ₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ₁_diff t).continuousAt
  have hγ₁_deriv_cont : Continuous (deriv γ₁) := by
    have hd : deriv γ₁ = fun k : ℝ ↦
        ((-2 * Real.cosh g * Real.sin k : ℝ) : ℂ) +
          ((2 * Real.sinh g * Real.cos k : ℝ) : ℂ) * Complex.I :=
      funext fun k ↦ (hasDerivAt_pbcCurve g γ k).deriv
    rw [hd]
    fun_prop
  have hγ₂_diff : ∀ t : ℝ, DifferentiableAt ℝ γ₂ t := fun t ↦
    differentiable_circleMap c R t
  have hγ₂_deriv_cont : Continuous (deriv γ₂) :=
    Complex.continuous_deriv_circleMap c R
  have hq_cont : Continuous q :=
    (hγ₁_cont.sub continuous_const).div ((continuous_circleMap c R).sub continuous_const)
      fun t ↦ sub_ne_zero.mpr (havoid₂ t)
  have hq_diff : ∀ t : ℝ, DifferentiableAt ℝ q t := fun t ↦
    ((hγ₁_diff t).sub_const z).div ((hγ₂_diff t).sub_const z')
      (sub_ne_zero.mpr (havoid₂ t))
  have hq_deriv_cont : Continuous (deriv q) := by
    have hd : deriv q = fun t : ℝ ↦
        (deriv γ₁ t * (γ₂ t - z') - (γ₁ t - z) * deriv γ₂ t) / (γ₂ t - z') ^ 2 := by
      ext t
      have h1 : HasDerivAt (fun s ↦ γ₁ s - z) (deriv γ₁ t) t :=
        ((hγ₁_diff t).hasDerivAt).sub_const z
      have h2 : HasDerivAt (fun s ↦ γ₂ s - z') (deriv γ₂ t) t :=
        ((hγ₂_diff t).hasDerivAt).sub_const z'
      exact (h1.div h2 (sub_ne_zero.mpr (havoid₂ t))).deriv
    rw [hd]
    refine Continuous.div
      ((hγ₁_deriv_cont.mul ((continuous_circleMap c R).sub continuous_const)).sub
        ((hγ₁_cont.sub continuous_const).mul hγ₂_deriv_cont))
      (((continuous_circleMap c R).sub continuous_const).pow 2)
      (fun t ↦ pow_ne_zero 2 (sub_ne_zero.mpr (havoid₂ t)))
  have hq_ftc : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv q t / q t =
      Complex.log (q (2 * Real.pi)) - Complex.log (q 0) :=
    open TauCeti.Contour in
    (intervalIntegrable_deriv_div_and_integral_deriv_div_eq_log_sub_log_of_mem_slitPlane_of_le
      Real.two_pi_pos.le hq_cont.continuousOn (fun t _ ↦ hq_diff t)
      hq_deriv_cont.continuousOn (fun t _ ↦ hq_slit t)
      (fun _ _ ↦ rfl) rfl rfl).2
  have hq_per : q (2 * Real.pi) = q 0 := by
    dsimp [q, γ₁, γ₂]
    have hp1 : pbcCurve g γ (2 * Real.pi) = pbcCurve g γ 0 := by
      simpa only [zero_add] using pbcCurve_periodic g γ 0
    have hp2 : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simpa only [zero_add] using periodic_circleMap c R 0
    rw [hp1, hp2]
  have hq_int_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv q t / q t = 0 := by
    rw [hq_ftc, hq_per, sub_self]
  have hlog_id : ∀ t : ℝ,
      (γ₁ t - z)⁻¹ * deriv γ₁ t =
        deriv q t / q t + (γ₂ t - z')⁻¹ * deriv γ₂ t := by
    intro t
    have hprod : HasDerivAt (fun s ↦ q s * (γ₂ s - z'))
        (deriv q t * (γ₂ t - z') + q t * deriv γ₂ t) t :=
      (hq_diff t).hasDerivAt.mul (((hγ₂_diff t).hasDerivAt).sub_const z')
    have hfun : (fun s ↦ q s * (γ₂ s - z')) = fun s ↦ γ₁ s - z := by
      ext s
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (havoid₂ s))
    have h1 : HasDerivAt (fun s ↦ γ₁ s - z) (deriv γ₁ t) t :=
      ((hγ₁_diff t).hasDerivAt).sub_const z
    rw [hfun] at hprod
    have hderiv_eq : deriv γ₁ t = deriv q t * (γ₂ t - z') + q t * deriv γ₂ t :=
      h1.unique hprod
    have hq_ne : q t ≠ 0 := Complex.slitPlane_ne_zero (hq_slit t)
    have h2_ne : γ₂ t - z' ≠ 0 := sub_ne_zero.mpr (havoid₂ t)
    have h1_eq : γ₁ t - z = q t * (γ₂ t - z') :=
      (div_mul_cancel₀ _ h2_ne).symm
    rw [h1_eq, hderiv_eq]
    field_simp [hq_ne, h2_ne]
  have hint₁ : IntervalIntegrable (fun t ↦ (γ₁ t - z)⁻¹ * deriv γ₁ t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
      hγ₁_cont.continuousOn (fun t _ ↦ havoid₁ t) (hγ₁_deriv_cont.intervalIntegrable _ _)
  have hint₂ : IntervalIntegrable (fun t ↦ (γ₂ t - z')⁻¹ * deriv γ₂ t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
      (continuous_circleMap c R).continuousOn (fun t _ ↦ havoid₂ t)
      (hγ₂_deriv_cont.intervalIntegrable _ _)
  have hint_q : IntervalIntegrable (fun t ↦ deriv q t / q t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hq_deriv_cont.div hq_cont fun t ↦ Complex.slitPlane_ne_zero (hq_slit t)).intervalIntegrable
      _ _
  have hw₁ : TauCeti.Contour.windingNumber γ₁ 0 (2 * Real.pi) z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (γ₁ t - z)⁻¹ * deriv γ₁ t :=
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance
      hγ₁_cont.continuousOn (fun t _ ↦ havoid₁ t) hint₁
  have hw₂ : TauCeti.Contour.windingNumber γ₂ 0 (2 * Real.pi) z' =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (γ₂ t - z')⁻¹ * deriv γ₂ t :=
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance
      (continuous_circleMap c R).continuousOn (fun t _ ↦ havoid₂ t) hint₂
  have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), (γ₁ t - z)⁻¹ * deriv γ₁ t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (γ₂ t - z')⁻¹ * deriv γ₂ t := by
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), (γ₁ t - z)⁻¹ * deriv γ₁ t
        = ∫ t in (0 : ℝ)..(2 * Real.pi),
            (deriv q t / q t + (γ₂ t - z')⁻¹ * deriv γ₂ t) :=
          intervalIntegral.integral_congr fun t _ ↦ hlog_id t
      _ = (∫ t in (0 : ℝ)..(2 * Real.pi), deriv q t / q t) +
            ∫ t in (0 : ℝ)..(2 * Real.pi), (γ₂ t - z')⁻¹ * deriv γ₂ t :=
          intervalIntegral.integral_add hint_q hint₂
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), (γ₂ t - z')⁻¹ * deriv γ₂ t := by
          rw [hq_int_zero, zero_add]
  rw [hw₁, hint_eq, ← hw₂, hcircle_wind]

/-- For `g > 0`, the PBC spectral curve has winding number `+1` around every OBC eigenvalue. -/
theorem windingNumber_pbcCurve_of_obcEigenvalue {N : ℕ} {g : ℝ} (hg : 0 < g)
    (γ : ℝ) (j : Fin N) :
    TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) (obcEigenvalue N γ j) = 1 :=
  windingNumber_pbcCurve_of_mem_interior hg
    (obcEigenvalue_mem_pbcEllipseInterior hg.ne' γ j)

/-- For `g = 0`, the PBC spectral curve has winding number `0` around every point outside the
collapsed segment `[-2 - iγ, 2 - iγ]`. -/
theorem windingNumber_pbcCurve_zero {γ : ℝ} {z : ℂ} (hz : z ∉ Set.range (pbcCurve 0 γ)) :
    TauCeti.Contour.windingNumber (pbcCurve 0 γ) 0 (2 * Real.pi) z = 0 := by
  have havoid : ∀ t : ℝ, pbcCurve 0 γ t ≠ z := fun t h ↦ hz ⟨t, h⟩
  have hderiv : deriv (pbcCurve 0 γ) = fun k : ℝ ↦ ((-2 * Real.sin k : ℝ) : ℂ) := by
    ext k
    have hd := hasDerivAt_pbcCurve 0 γ k
    rw [Real.cosh_zero, Real.sinh_zero, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul,
      add_zero] at hd
    simpa only [mul_one] using hd.deriv
  have hcont : Continuous (pbcCurve 0 γ) :=
    continuous_iff_continuousAt.mpr fun k ↦
      (hasDerivAt_pbcCurve 0 γ k).differentiableAt.continuousAt
  have hderiv_cont : Continuous (deriv (pbcCurve 0 γ)) := by
    rw [hderiv]
    fun_prop
  have hint : IntervalIntegrable (fun t ↦ (pbcCurve 0 γ t - z)⁻¹ * deriv (pbcCurve 0 γ) t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont.continuousOn
      (fun t _ ↦ havoid t) (hderiv_cont.intervalIntegrable _ _)
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont.continuousOn
    (fun t _ ↦ havoid t) hint]
  let f : ℝ → ℂ := fun t ↦ (pbcCurve 0 γ t - z)⁻¹ * deriv (pbcCurve 0 γ) t
  have hsym : ∀ t : ℝ, f (2 * Real.pi - t) = -f t := by
    intro t
    dsimp [f]
    have hc : pbcCurve 0 γ (2 * Real.pi - t) = pbcCurve 0 γ t := by
      rw [pbcCurve_eq_re_add_im, pbcCurve_eq_re_add_im, Real.cosh_zero, Real.sinh_zero]
      have hcos : Real.cos (2 * Real.pi - t) = Real.cos t := by
        rw [Real.cos_sub]
        simp
      simp [hcos]
    have hd : deriv (pbcCurve 0 γ) (2 * Real.pi - t) = -deriv (pbcCurve 0 γ) t := by
      rw [hderiv]
      dsimp only
      rw [Real.sin_two_pi_sub]
      push_cast
      ring
    rw [hc, hd]
    ring
  have hcomp : ∫ t in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    simpa only [sub_zero, sub_self] using
      (intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := 2 * Real.pi)
        (2 * Real.pi))
  have hneg : ∫ t in (0 : ℝ)..(2 * Real.pi), f t =
      -∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), f t
        = ∫ t in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - t) := hcomp.symm
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), (-f t) :=
          intervalIntegral.integral_congr fun t _ ↦ hsym t
      _ = -∫ t in (0 : ℝ)..(2 * Real.pi), f t := intervalIntegral.integral_neg
  have hI0 : ∫ t in (0 : ℝ)..(2 * Real.pi), f t = 0 := by
    have h2 : 2 * ∫ t in (0 : ℝ)..(2 * Real.pi), f t = 0 := by
      calc 2 * ∫ t in (0 : ℝ)..(2 * Real.pi), f t
          = (∫ t in (0 : ℝ)..(2 * Real.pi), f t) + ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
            ring
        _ = 0 := eq_neg_iff_add_eq_zero.mp hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t = 0
  rw [hI0, mul_zero]

private lemma fourier_unit_ne_zero (k : ℤ) (t : UnitAddCircle) :
    fourier (T := 1) k t ≠ 0 := by
  have hnorm : ‖fourier (T := 1) k t‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)

private lemma hatanoSymbol_sub_ne_zero_of_mem_interior {g γ : ℝ} (hg : g ≠ 0) {z : ℂ}
    (hz : z ∈ pbcEllipseInterior g γ) (t : UnitAddCircle) :
    (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) t ≠ 0 := by
  rw [mem_pbcEllipseInterior_iff] at hz
  intro h0
  rw [ContinuousMap.sub_apply, hatanoSymbol_apply, ContinuousMap.const_apply, sub_eq_zero] at h0
  let u : ℂ := fourier (T := 1) 1 t
  have hu_norm : ‖u‖ = 1 := by
    change ‖fourier (T := 1) 1 t‖ = 1
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hu_normSq : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
  have hu_star : fourier (T := 1) (-1 : ℤ) t = star u := by
    rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, fourier_neg]
    rfl
  have hz_eq : z + Complex.I * (γ : ℂ) =
      (Real.exp (-g) : ℂ) * u + (Real.exp g : ℂ) * star u := by
    rw [← h0, hu_star]
    ring
  have hre : z.re = 2 * Real.cosh g * u.re := by
    have h := congrArg Complex.re hz_eq
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_self, add_zero, mul_zero,
      RCLike.star_def, Complex.conj_re] at h
    rw [Real.cosh_eq]
    linarith
  have him : z.im + γ = -(2 * Real.sinh g) * u.im := by
    have h := congrArg Complex.im hz_eq
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, RCLike.star_def,
      Complex.conj_im, mul_neg] at h
    rw [Real.sinh_eq]
    linarith
  have hch_ne : 2 * Real.cosh g ≠ 0 := by positivity
  have hsh0 : Real.sinh g ≠ 0 := Real.sinh_eq_zero.not.mpr hg
  have hsh_ne : 2 * Real.sinh g ≠ 0 := mul_ne_zero two_ne_zero hsh0
  have hsum : (z.re / (2 * Real.cosh g)) ^ 2 + ((z.im + γ) / (2 * Real.sinh g)) ^ 2 = 1 := by
    rw [hre, him, mul_div_cancel_left₀ _ hch_ne,
      show -(2 * Real.sinh g) * u.im / (2 * Real.sinh g) = -u.im by field_simp, neg_sq]
    simpa only [Complex.normSq_apply, ← sq] using hu_normSq
  linarith [hz.2]

/-- For `g > 0` and any `z ∈ pbcEllipseInterior g γ`, the Toeplitz symbol `hatanoSymbol g γ - z`
is nowhere vanishing and has circle winding number `-1` (clockwise traversal of `UnitAddCircle`
relative to `pbcCurve`). -/
theorem circleWindingNumber_hatanoSymbol_sub_of_pos {g γ : ℝ} (hg : 0 < g) {z : ℂ}
    (hz : z ∈ pbcEllipseInterior g γ) :
    (∀ t : UnitAddCircle, (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) t ≠ 0) ∧
      TauCeti.circleWindingNumber (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) =
        -1 := by
  have ha : ∀ t : UnitAddCircle,
      (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) t ≠ 0 :=
    hatanoSymbol_sub_ne_zero_of_mem_interior hg.ne' hz
  refine ⟨ha, (TauCeti.circleWindingNumber_eq_iff ha).mpr ?_⟩
  rw [mem_pbcEllipseInterior_iff] at hz
  let q : UnitAddCircle → ℂ := fun t ↦
    (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) t / fourier (T := 1) (-1 : ℤ) t
  have hq_cont : ContinuousOn q Set.univ :=
    ((hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z).continuous.div
      (fourier (T := 1) (-1 : ℤ)).continuous (fourier_unit_ne_zero (-1))).continuousOn
  refine TauCeti.hasContinuousLogOn_of_mapsTo_slitPlane hq_cont fun t _ ↦ ?_
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  let c : ℝ := -(q t).re
  have hc_nn : 0 ≤ c := neg_nonneg.mpr hre_le
  have hq_eq : q t = (-c : ℂ) := by
    apply Complex.ext
    · simp [c]
    · rw [him_eq]
      simp
  let u : ℂ := fourier (T := 1) 1 t
  have hu_norm : ‖u‖ = 1 := by
    change ‖fourier (T := 1) 1 t‖ = 1
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hu_normSq : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
  have hu_star : fourier (T := 1) (-1 : ℤ) t = star u := by
    rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, fourier_neg]
    rfl
  have hq_mul : (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) t =
      (-c : ℂ) * star u := by
    have hq_val : q t = (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) t /
        fourier (T := 1) (-1 : ℤ) t := rfl
    have hmul := congrArg (· * fourier (T := 1) (-1 : ℤ) t) hq_eq
    rw [hq_val, div_mul_cancel₀ _ (fourier_unit_ne_zero (-1) t), hu_star] at hmul
    exact hmul
  rw [ContinuousMap.sub_apply, hatanoSymbol_apply, ContinuousMap.const_apply, hu_star] at hq_mul
  have hz_eq : z + Complex.I * (γ : ℂ) =
      (Real.exp (-g) : ℂ) * u + ((Real.exp g + c : ℝ) : ℂ) * star u := by
    calc z + Complex.I * (γ : ℂ)
        = (Real.exp (-g) : ℂ) * u + (Real.exp g : ℂ) * star u - (-c : ℂ) * star u := by
          rw [← hq_mul]; ring
      _ = (Real.exp (-g) : ℂ) * u + ((Real.exp g + c : ℝ) : ℂ) * star u := by
          rw [Complex.ofReal_add]
          ring
  have hre : z.re = (2 * Real.cosh g + c) * u.re := by
    have h := congrArg Complex.re hz_eq
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_self, add_zero, mul_zero,
      RCLike.star_def, Complex.conj_re] at h
    rw [Real.cosh_eq]
    linarith
  have him : z.im + γ = -(2 * Real.sinh g + c) * u.im := by
    have h := congrArg Complex.im hz_eq
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, RCLike.star_def,
      Complex.conj_im, mul_neg] at h
    rw [Real.sinh_eq]
    linarith
  have hsh_pos : 0 < 2 * Real.sinh g := by linarith [Real.sinh_pos_iff.mpr hg]
  have hch_pos : 0 < 2 * Real.cosh g := by positivity
  have h1 : u.re ^ 2 ≤ (z.re / (2 * Real.cosh g)) ^ 2 := by
    rw [hre, mul_div_right_comm, mul_pow]
    have hge : 1 ≤ ((2 * Real.cosh g + c) / (2 * Real.cosh g)) ^ 2 := by
      have : 1 ≤ (2 * Real.cosh g + c) / (2 * Real.cosh g) :=
        (one_le_div hch_pos).mpr (by linarith)
      nlinarith
    exact le_mul_of_one_le_left (sq_nonneg u.re) hge
  have h2 : u.im ^ 2 ≤ ((z.im + γ) / (2 * Real.sinh g)) ^ 2 := by
    rw [him, neg_mul, neg_div, neg_sq, mul_div_right_comm, mul_pow]
    have hge : 1 ≤ ((2 * Real.sinh g + c) / (2 * Real.sinh g)) ^ 2 := by
      have : 1 ≤ (2 * Real.sinh g + c) / (2 * Real.sinh g) :=
        (one_le_div hsh_pos).mpr (by linarith)
      nlinarith
    exact le_mul_of_one_le_left (sq_nonneg u.im) hge
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← sq] using hu_normSq
  linarith [hz.2]

private lemma hatanoToeplitz_sub_eq_continuousToeplitz (g γ : ℝ) (z : ℂ) :
    hatanoToeplitz g γ - z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
      TauCeti.continuousToeplitz (hatanoSymbol g γ - ContinuousMap.const UnitAddCircle z) := by
  rw [hatanoToeplitz_def, map_sub, TauCeti.continuousToeplitz_const]
  rfl

/-- For `g ≠ 0` and any `z ∈ pbcEllipseInterior g γ`, the shifted semi-infinite Toeplitz
operator `hatanoToeplitz g γ - z • 1` is Fredholm on `TauCeti.HardySpace`. -/
theorem isFredholm_hatanoToeplitz_sub {g γ : ℝ} (hg : g ≠ 0) {z : ℂ}
    (hz : z ∈ pbcEllipseInterior g γ) :
    (hatanoToeplitz g γ - z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).IsFredholm := by
  rw [hatanoToeplitz_sub_eq_continuousToeplitz, TauCeti.isFredholm_continuousToeplitz_iff]
  exact hatanoSymbol_sub_ne_zero_of_mem_interior hg hz

/-- For `g > 0` and any `z ∈ pbcEllipseInterior g γ`, the Fredholm index of
`hatanoToeplitz g γ - z • 1` on `TauCeti.HardySpace` is `+1`. -/
theorem index_hatanoToeplitz_sub_of_pos {g γ : ℝ} (hg : 0 < g) {z : ℂ}
    (hz : z ∈ pbcEllipseInterior g γ) :
    (hatanoToeplitz g γ - z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).index = 1 := by
  obtain ⟨ha, hwind⟩ := circleWindingNumber_hatanoSymbol_sub_of_pos hg hz
  rw [hatanoToeplitz_sub_eq_continuousToeplitz, TauCeti.index_continuousToeplitz ha, hwind,
    neg_neg]

/-- For `g > 0` and `|γ| < 2 sinh g`, `0` lies inside the PBC spectral ellipse, so
`hatanoToeplitz g γ` is Fredholm of index `+1`. -/
theorem index_hatanoToeplitz_of_pos {g γ : ℝ} (hg : 0 < g) (hγ : |γ| < 2 * Real.sinh g) :
    (hatanoToeplitz g γ).IsFredholm ∧ (hatanoToeplitz g γ).index = 1 := by
  have hsh2 : 0 < 2 * Real.sinh g := by linarith [Real.sinh_pos_iff.mpr hg]
  have hz0 : (0 : ℂ) ∈ pbcEllipseInterior g γ := by
    rw [mem_pbcEllipseInterior_iff]
    refine ⟨hg.ne', ?_⟩
    simp only [Complex.zero_re, zero_div, zero_pow two_ne_zero, Complex.zero_im, zero_add,
      sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hsh2]
    exact (div_lt_one hsh2).mpr hγ
  have hsub0 : hatanoToeplitz g γ -
      (0 : ℂ) • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = hatanoToeplitz g γ := by
    rw [hatanoToeplitz_sub_eq_continuousToeplitz,
      show hatanoSymbol g γ - ContinuousMap.const UnitAddCircle (0 : ℂ) = hatanoSymbol g γ from
        by ext t; simp,
      ← hatanoToeplitz_def]
  have hF : (hatanoToeplitz g γ).IsFredholm :=
    hsub0 ▸ isFredholm_hatanoToeplitz_sub hg.ne' hz0
  have hind : (hatanoToeplitz g γ).index = 1 := by
    rw [← hsub0]
    exact index_hatanoToeplitz_sub_of_pos hg hz0
  exact ⟨hF, hind⟩

/-- For `g > 0`, every OBC eigenvalue `obcEigenvalue N γ j` yields a Fredholm Toeplitz operator
`hatanoToeplitz g γ - obcEigenvalue N γ j • 1` of index `+1`. -/
theorem index_hatanoToeplitz_sub_obcEigenvalue {N : ℕ} {g : ℝ} (hg : 0 < g)
    (γ : ℝ) (j : Fin N) :
    (hatanoToeplitz g γ -
        obcEigenvalue N γ j • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).IsFredholm ∧
      (hatanoToeplitz g γ -
        obcEigenvalue N γ j • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).index = 1 :=
  have hz := obcEigenvalue_mem_pbcEllipseInterior hg.ne' γ j
  ⟨isFredholm_hatanoToeplitz_sub hg.ne' hz, index_hatanoToeplitz_sub_of_pos hg hz⟩

/-- **Erratum witness (Section II sign discrepancy `ind = -W`)**: for every `g > 0` and `γ : ℝ`,
the OBC eigenvalue `z = obcEigenvalue 2 γ 0` lies inside the PBC ellipse with winding number
`W(z) = +1`, yet the shifted semi-infinite Toeplitz operator `hatanoToeplitz g γ - z • 1` has
Fredholm index `+1 ≠ -1 = -W(z)`. -/
theorem erratum_ind_eq_neg_winding_false {g : ℝ} (hg : 0 < g) (γ : ℝ) :
    let z : ℂ := obcEigenvalue 2 γ ⟨0, by omega⟩
    z ∈ spectrum ℂ (hatanoNelson 2 g γ) ∧
      TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) z = 1 ∧
      (hatanoToeplitz g γ - z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).IsFredholm ∧
      (hatanoToeplitz g γ - z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).index = 1 ∧
      (((hatanoToeplitz g γ -
          z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).index : ℤ) : ℂ) ≠
        -TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) z := by
  intro z
  have hspec : z ∈ spectrum ℂ (hatanoNelson 2 g γ) := by
    rw [spectrum_hatanoNelson]
    exact ⟨⟨0, by omega⟩, rfl⟩
  have hwind : TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) z = 1 :=
    windingNumber_pbcCurve_of_obcEigenvalue hg γ ⟨0, by omega⟩
  obtain ⟨hF, hind⟩ :=
    index_hatanoToeplitz_sub_obcEigenvalue (N := 2) hg γ ⟨0, by omega⟩
  refine ⟨hspec, hwind, hF, hind, ?_⟩
  rw [hind, hwind]
  norm_num

/-- **Erratum witness at `z = 0`**: when `g > 0` and `|γ| < 2 sinh g`, `0` lies inside the PBC
ellipse with winding number `W(0) = +1`, yet `hatanoToeplitz g γ` has Fredholm index `+1 ≠ -1`. -/
theorem erratum_ind_hatanoToeplitz_zero_ne_neg_winding {g γ : ℝ} (hg : 0 < g)
    (hγ : |γ| < 2 * Real.sinh g) :
    TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) 0 = 1 ∧
      (hatanoToeplitz g γ).IsFredholm ∧
      (hatanoToeplitz g γ).index = 1 ∧
      (((hatanoToeplitz g γ).index : ℤ) : ℂ) ≠
        -TauCeti.Contour.windingNumber (pbcCurve g γ) 0 (2 * Real.pi) 0 := by
  have hsh2 : 0 < 2 * Real.sinh g := by linarith [Real.sinh_pos_iff.mpr hg]
  have hz0 : (0 : ℂ) ∈ pbcEllipseInterior g γ := by
    rw [mem_pbcEllipseInterior_iff]
    refine ⟨hg.ne', ?_⟩
    simp only [Complex.zero_re, zero_div, zero_pow two_ne_zero, Complex.zero_im, zero_add,
      sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hsh2]
    exact (div_lt_one hsh2).mpr hγ
  have hwind := windingNumber_pbcCurve_of_mem_interior hg hz0
  obtain ⟨hF, hind⟩ := index_hatanoToeplitz_of_pos hg hγ
  refine ⟨hwind, hF, hind, ?_⟩
  rw [hind, hwind]
  norm_num

end Papers.arxiv_2206_11879
