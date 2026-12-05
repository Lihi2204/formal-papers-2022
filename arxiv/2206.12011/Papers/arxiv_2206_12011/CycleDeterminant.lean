module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Circulant Precision Matrices, Determinants, and Hellinger Cycle Affinity Bounds

This module formalizes the trigonometric product identity
`\prod_{k=0}^{m-1} (1 + a^2 - 2 a \cos(2\pi k / m)) = (1 - a^m)^2`, the symmetric circulant
precision matrix `cyclePrecisionMatrix ρ m` arising on an `m`-cycle of paired Gaussian rows, its
positive definiteness and exact determinant `(1 - \rho^4)^{-m} (1 - \rho^{2m})^2`, and the
Hellinger cycle affinity determinant lower bound for `m \ge 2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.prod_one_add_sq_sub_two_mul_cos_eq`: trigonometric product identity
  `\prod_{k : Fin m} (1 + a^2 - 2 a \cos(2\pi k / m)) = (1 - a^m)^2` for `1 \le m`.
* `Papers.arxiv_2206_12011.cyclePrecisionRow` and
  `Papers.arxiv_2206_12011.cyclePrecisionMatrix`: first row and symmetric circulant precision
  matrix `I_m - R` on an `m`-cycle.
* `Papers.arxiv_2206_12011.posDef_cyclePrecisionMatrix` and
  `Papers.arxiv_2206_12011.det_cyclePrecisionMatrix_eq`: positive definiteness and exact
  determinant `(1 - \rho^4)^{-m} (1 - \rho^{2m})^2` for `|ρ| < 1` and `1 \le m`.
* `Papers.arxiv_2206_12011.hellinger_cycle_affinity_bound`: lower bound on the Hellinger
  cycle affinity determinant factor for `m \ge 2`.

## Source correspondence

* `app-Converse.tex` (`lemma: cycle-exp`):
  `prod_one_add_sq_sub_two_mul_cos_eq`, `cyclePrecisionMatrix`, `det_cyclePrecisionMatrix_eq`.
* `3-Results.tex` (`thm:recoveryachievable`):
  `hellinger_cycle_affinity_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real
open scoped BigOperators

namespace Papers.arxiv_2206_12011

private lemma prod_one_sub_mul_primitiveRoot {m : ℕ} (hm : 1 ≤ m) {ε : ℂ}
    (hε : IsPrimitiveRoot ε m) (z : ℂ) :
    ∏ k : Fin m, (1 - z * ε ^ (k : ℕ)) = 1 - z ^ m := by
  have hm_pos : 0 < m := by omega
  have hm0 : m ≠ 0 := by omega
  have hne : NeZero m := ⟨hm0⟩
  by_cases hz : z = 0
  · subst hz
    rw [zero_pow hm0, sub_zero]
    simp
  · have hroots : Polynomial.nthRootsFinset m (1 : ℂ) =
        Finset.univ.image (fun k : Fin m => ε ^ (k : ℕ)) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        rw [Polynomial.mem_nthRootsFinset hm_pos] at hw
        obtain ⟨k, hk, hpow⟩ := hε.eq_pow_of_pow_eq_one hw
        exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hpow⟩
      · rw [Finset.card_image_of_injective _ (fun i j hij =>
          Fin.ext (hε.pow_inj i.isLt j.isLt hij)), Finset.card_univ, Fintype.card_fin m,
          hε.card_nthRootsFinset]
    have hpoly : (Polynomial.X ^ m - 1 : Polynomial ℂ) =
        ∏ k : Fin m, (Polynomial.X - Polynomial.C (ε ^ (k : ℕ))) := by
      rw [Polynomial.X_pow_sub_one_eq_prod hm_pos hε, hroots, Finset.prod_image]
      intro i _ j _ hij
      exact Fin.ext (hε.pow_inj i.isLt j.isLt hij)
    have heval := congrArg (fun p : Polynomial ℂ => p.eval z⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hfactor : ∏ k : Fin m, (1 - z * ε ^ (k : ℕ)) =
        z ^ m * ∏ k : Fin m, (z⁻¹ - ε ^ (k : ℕ)) := by
      calc ∏ k : Fin m, (1 - z * ε ^ (k : ℕ))
          = ∏ k : Fin m, z * (z⁻¹ - ε ^ (k : ℕ)) := by
              refine Finset.prod_congr rfl fun k _ => ?_
              field_simp
        _ = (∏ _k : Fin m, z) * ∏ k : Fin m, (z⁻¹ - ε ^ (k : ℕ)) :=
              Finset.prod_mul_distrib
        _ = z ^ m * ∏ k : Fin m, (z⁻¹ - ε ^ (k : ℕ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin m]
    rw [hfactor, ← heval, inv_pow]
    have hzm : z ^ m ≠ 0 := pow_ne_zero m hz
    field_simp

/-- Trigonometric product identity: for every `1 ≤ m` and `a : ℝ`,
`\prod_{k : Fin m} (1 + a^2 - 2 a \cos(2\pi k / m)) = (1 - a^m)^2`. -/
theorem prod_one_add_sq_sub_two_mul_cos_eq {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    ∏ k : Fin m, (1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m)) =
      (1 - a ^ m) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0
  have hp1 := prod_one_sub_mul_primitiveRoot hm hζ (a : ℂ)
  have hp2 := prod_one_sub_mul_primitiveRoot hm hζ.inv (a : ℂ)
  have hprod_c :
      (∏ k : Fin m, ((1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m) : ℝ) : ℂ)) =
        (((1 - a ^ m) ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ k : Fin m,
        ((1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m) : ℝ) : ℂ) =
          (1 - (a : ℂ) * ζ ^ (k : ℕ)) * (1 - (a : ℂ) * ζ⁻¹ ^ (k : ℕ)) := by
      intro k
      have hzk : ζ ^ (k : ℕ) =
          Complex.exp (((2 * Real.pi * (k : ℝ) / m : ℝ) : ℂ) * Complex.I) := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast]
        ring
      have hzk_inv : ζ⁻¹ ^ (k : ℕ) =
          Complex.exp (-(((2 * Real.pi * (k : ℝ) / m : ℝ) : ℂ) * Complex.I)) := by
        rw [inv_pow, hzk, ← Complex.exp_neg]
      have hmul_inv : ζ ^ (k : ℕ) * ζ⁻¹ ^ (k : ℕ) = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _))]
      have hsum_cos : ζ ^ (k : ℕ) + ζ⁻¹ ^ (k : ℕ) =
          2 * (Real.cos (2 * Real.pi * (k : ℝ) / m) : ℂ) := by
        rw [hzk, hzk_inv, Complex.ofReal_cos, Complex.cos, ← neg_mul]
        ring
      calc
        ((1 + a ^ 2 - 2 * a * Real.cos (2 * Real.pi * (k : ℝ) / m) : ℝ) : ℂ)
          = 1 + (a : ℂ) ^ 2 * (ζ ^ (k : ℕ) * ζ⁻¹ ^ (k : ℕ)) -
              (a : ℂ) * (ζ ^ (k : ℕ) + ζ⁻¹ ^ (k : ℕ)) := by
              rw [hmul_inv, hsum_cos, mul_one]
              push_cast
              ring
        _ = (1 - (a : ℂ) * ζ ^ (k : ℕ)) * (1 - (a : ℂ) * ζ⁻¹ ^ (k : ℕ)) := by ring
    simp_rw [hterm, Finset.prod_mul_distrib, hp1, hp2]
    push_cast
    ring
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hprod_c)

/-- Modulo evaluation of `((i + 1 : Fin m) : ℕ)` for `[NeZero m]`. -/
lemma val_add_one_fin {m : ℕ} [NeZero m] (i : Fin m) :
    ((i + 1 : Fin m) : ℕ) = ((i : ℕ) + 1) % m := by
  rw [Fin.val_add]
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) with rfl | hm
  · simp
  · simp [Nat.mod_eq_of_lt hm]

/-- First row of the symmetric circulant precision matrix `I_m - R` on an `m`-cycle. -/
def cyclePrecisionRow (ρ : ℝ) (m : ℕ) : Fin m → ℝ :=
  fun k : Fin m =>
    (if (k : ℕ) = 0 then 1 else 0) -
      (ρ ^ 2 / (1 - ρ ^ 4)) *
        (-2 * ρ ^ 2 * (if (k : ℕ) = 0 then 1 else 0) +
          (if (k : ℕ) = 1 % m then 1 else 0) + (if ((k : ℕ) + 1) % m = 0 then 1 else 0))

/-- Defining formula for `cyclePrecisionRow`. -/
theorem cyclePrecisionRow_def (ρ : ℝ) (m : ℕ) :
    cyclePrecisionRow ρ m =
      fun k : Fin m =>
        (if (k : ℕ) = 0 then 1 else 0) -
          (ρ ^ 2 / (1 - ρ ^ 4)) *
            (-2 * ρ ^ 2 * (if (k : ℕ) = 0 then 1 else 0) +
              (if (k : ℕ) = 1 % m then 1 else 0) + (if ((k : ℕ) + 1) % m = 0 then 1 else 0)) :=
  rfl

/-- Coordinate evaluation of `cyclePrecisionRow`. -/
@[simp, grind =]
theorem cyclePrecisionRow_apply (ρ : ℝ) (m : ℕ) (k : Fin m) :
    cyclePrecisionRow ρ m k =
      (if (k : ℕ) = 0 then 1 else 0) -
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          (-2 * ρ ^ 2 * (if (k : ℕ) = 0 then 1 else 0) +
            (if (k : ℕ) = 1 % m then 1 else 0) + (if ((k : ℕ) + 1) % m = 0 then 1 else 0)) :=
  rfl

/-- Evaluation of `cyclePrecisionRow` using `Fin m` numerals when `[NeZero m]`. -/
theorem cyclePrecisionRow_apply_neZero (ρ : ℝ) (m : ℕ) [NeZero m] (k : Fin m) :
    cyclePrecisionRow ρ m k =
      (if k = 0 then 1 else 0) -
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          (-2 * ρ ^ 2 * (if k = 0 then 1 else 0) +
            (if k = 1 then 1 else 0) + (if k = -1 then 1 else 0)) := by
  rw [cyclePrecisionRow_apply]
  have h0 : ((k : ℕ) = 0) ↔ (k = 0) := by rw [Fin.ext_iff, Fin.val_zero]
  have h1 : ((k : ℕ) = 1 % m) ↔ (k = 1) := by
    rw [Fin.ext_iff]
    simp
  have hm1 : (((k : ℕ) + 1) % m = 0) ↔ (k = -1) := by
    rw [eq_neg_iff_add_eq_zero, Fin.ext_iff, val_add_one_fin, Fin.val_zero]
  simp only [h0, h1, hm1]

/-- Symmetric circulant precision matrix `I_m - R` on an `m`-cycle. -/
def cyclePrecisionMatrix (ρ : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j : Fin m =>
    (if i = j then 1 else 0) -
      (ρ ^ 2 / (1 - ρ ^ 4)) *
        (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
          (if (j : ℕ) = ((i : ℕ) + 1) % m then 1 else 0) +
          (if (i : ℕ) = ((j : ℕ) + 1) % m then 1 else 0))

/-- Defining formula for `cyclePrecisionMatrix`. -/
theorem cyclePrecisionMatrix_def (ρ : ℝ) (m : ℕ) :
    cyclePrecisionMatrix ρ m =
      fun i j : Fin m =>
        (if i = j then 1 else 0) -
          (ρ ^ 2 / (1 - ρ ^ 4)) *
            (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
              (if (j : ℕ) = ((i : ℕ) + 1) % m then 1 else 0) +
              (if (i : ℕ) = ((j : ℕ) + 1) % m then 1 else 0)) :=
  rfl

/-- Entrywise evaluation of `cyclePrecisionMatrix`. -/
@[simp, grind =]
theorem cyclePrecisionMatrix_apply (ρ : ℝ) (m : ℕ) (i j : Fin m) :
    cyclePrecisionMatrix ρ m i j =
      (if i = j then 1 else 0) -
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
            (if (j : ℕ) = ((i : ℕ) + 1) % m then 1 else 0) +
            (if (i : ℕ) = ((j : ℕ) + 1) % m then 1 else 0)) :=
  rfl

/-- Entrywise evaluation of `cyclePrecisionMatrix` using `Fin m` addition when `[NeZero m]`. -/
theorem cyclePrecisionMatrix_apply_neZero (ρ : ℝ) (m : ℕ) [NeZero m] (i j : Fin m) :
    cyclePrecisionMatrix ρ m i j =
      (if i = j then 1 else 0) -
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
            (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0)) := by
  rw [cyclePrecisionMatrix_apply]
  have h1 : ((j : ℕ) = ((i : ℕ) + 1) % m) ↔ (j = i + 1) := by
    rw [Fin.ext_iff, val_add_one_fin]
  have h2 : ((i : ℕ) = ((j : ℕ) + 1) % m) ↔ (i = j + 1) := by
    rw [Fin.ext_iff, val_add_one_fin]
  simp only [h1, h2]

/-- `cyclePrecisionMatrix ρ m` is the row-circulant matrix generated by `cyclePrecisionRow ρ m`. -/
theorem cyclePrecisionMatrix_eq_rowCirculant (ρ : ℝ) (m : ℕ) :
    cyclePrecisionMatrix ρ m = Matrix.rowCirculant (cyclePrecisionRow ρ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i
    exact Fin.elim0 i
  · have : NeZero m := ⟨hm.ne'⟩
    ext i j
    rw [cyclePrecisionMatrix_apply_neZero, Matrix.rowCirculant_apply,
      cyclePrecisionRow_apply_neZero]
    have h0 : (j - i = 0) ↔ (i = j) := sub_eq_zero.trans eq_comm
    have h1 : (j - i = 1) ↔ (j = i + 1) := sub_eq_iff_eq_add.trans (by rw [add_comm])
    have hm1 : (j - i = -1) ↔ (i = j + 1) := by
      rw [sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm 1 j, eq_comm]
    simp only [h0, h1, hm1]

/-- `cyclePrecisionMatrix ρ m` is Hermitian (symmetric). -/
theorem isHermitian_cyclePrecisionMatrix (ρ : ℝ) (m : ℕ) :
    (cyclePrecisionMatrix ρ m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, cyclePrecisionMatrix_apply,
    eq_comm (a := j) (b := i)]
  ring

/-- Quadratic form evaluation for symmetric circulant tridiagonal matrices on `Fin m`. -/
lemma dotProduct_mulVec_tridiagonal {m : ℕ} [NeZero m] (α β : ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ (Matrix.of (fun i j : Fin m =>
      α * (if i = j then 1 else 0) +
        β * ((if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0)))).mulVec y =
      α * (∑ i : Fin m, y i ^ 2) + 2 * β * (∑ i : Fin m, y i * y (i + 1)) := by
  dsimp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  simp_rw [Finset.mul_sum]
  have hsum_step : (∑ i : Fin m, ∑ j : Fin m,
      y i * ((α * (if i = j then (1 : ℝ) else 0) +
        β * ((if j = i + 1 then (1 : ℝ) else 0) + (if i = j + 1 then (1 : ℝ) else 0))) * y j)) =
      ∑ i : Fin m, ∑ j : Fin m,
        (α * ((if i = j then (1 : ℝ) else 0) * (y i * y j)) +
          β * ((if j = i + 1 then (1 : ℝ) else 0) * (y i * y j)) +
          β * ((if i = j + 1 then (1 : ℝ) else 0) * (y i * y j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_step]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd : (∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * (y i * y j)) =
      ∑ i : Fin m, y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      simp only [hj.symm, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hu : (∑ i : Fin m, ∑ j : Fin m, (if j = i + 1 then (1 : ℝ) else 0) * (y i * y j)) =
      ∑ i : Fin m, y i * y (i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hj
      simp only [hj, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hl : (∑ i : Fin m, ∑ j : Fin m, (if i = j + 1 then (1 : ℝ) else 0) * (y i * y j)) =
      ∑ i : Fin m, y i * y (i + 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (j + 1)]
    · simp [mul_comm]
    · intro i _ hi
      simp only [hi, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hd, hu, hl]
  ring

/-- `cyclePrecisionMatrix ρ m` is positive definite for `|ρ| < 1` and `1 ≤ m`. -/
theorem posDef_cyclePrecisionMatrix {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ} (hm : 1 ≤ m) :
    (cyclePrecisionMatrix ρ m).PosDef := by
  have : NeZero m := ⟨by omega⟩
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith [abs_lt.1 hρ]
  have h1m4 : 0 < 1 - ρ ^ 4 := by nlinarith [sq_nonneg ρ]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_cyclePrecisionMatrix ρ m, fun y hy => ?_⟩
  simp only [star_trivial]
  have hmat : cyclePrecisionMatrix ρ m = Matrix.of (fun i j : Fin m =>
      (1 + 2 * ρ ^ 4 / (1 - ρ ^ 4)) * (if i = j then 1 else 0) +
        (-(ρ ^ 2 / (1 - ρ ^ 4))) *
          ((if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))) := by
    ext i j
    rw [cyclePrecisionMatrix_apply_neZero, Matrix.of_apply]
    ring
  have hquad :
      y ⬝ᵥ (cyclePrecisionMatrix ρ m).mulVec y =
        (1 + 2 * ρ ^ 4 / (1 - ρ ^ 4)) * (∑ i : Fin m, y i ^ 2) -
          (ρ ^ 2 / (1 - ρ ^ 4)) * (2 * ∑ i : Fin m, y i * y (i + 1)) := by
    rw [hmat, dotProduct_mulVec_tridiagonal]
    ring
  have hshift_sq : ∑ i : Fin m, y (i + 1) ^ 2 = ∑ i : Fin m, y i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun i => y i ^ 2)
  have hcs : 2 * ∑ i : Fin m, y i * y (i + 1) ≤ 2 * ∑ i : Fin m, y i ^ 2 := by
    have hle : ∑ i : Fin m, (2 * (y i * y (i + 1))) ≤ ∑ i : Fin m, (y i ^ 2 + y (i + 1) ^ 2) :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (y i - y (i + 1))]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift_sq] at hle
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left hcs (div_nonneg (sq_nonneg ρ) h1m4.le)
  have hcoeff_pos : 0 < (1 - ρ ^ 2) / (1 + ρ ^ 2) := div_pos (by linarith) (by positivity)
  have hcoeff_eq :
      (1 + 2 * ρ ^ 4 / (1 - ρ ^ 4)) - (ρ ^ 2 / (1 - ρ ^ 4)) * 2 =
        (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
    have h1m : 1 - ρ ^ 2 ≠ 0 := by linarith
    have h1m4_ne : 1 - ρ ^ 4 ≠ 0 := h1m4.ne'
    field_simp
    ring
  have hsum_pos : 0 < ∑ i : Fin m, y i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Finset.sum_pos' (fun j _ => sq_nonneg (y j)) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩
  have hlower : ((1 - ρ ^ 2) / (1 + ρ ^ 2)) * (∑ i : Fin m, y i ^ 2) ≤
      y ⬝ᵥ (cyclePrecisionMatrix ρ m).mulVec y := by
    rw [hquad, ← hcoeff_eq]
    linarith
  exact lt_of_lt_of_le (mul_pos hcoeff_pos hsum_pos) hlower

private lemma pow_val_add_of_pow_eq_one {m : ℕ} {z : ℂ} (hz : z ^ m = 1) (i j : Fin m) :
    z ^ ((i + j : Fin m) : ℕ) = z ^ (i : ℕ) * z ^ (j : ℕ) := by
  rw [Fin.val_add, ← pow_add]
  have hmod : ∀ k : ℕ, z ^ (k % m) = z ^ k := fun k => by
    conv_rhs => rw [← Nat.div_add_mod k m]
    rw [pow_add, pow_mul, hz, one_pow, one_mul]
  exact hmod ((i : ℕ) + (j : ℕ))

/-- Exact determinant formula for the symmetric circulant cycle precision matrix `I_m - R`:
`\det(cyclePrecisionMatrix ρ m) = (1 - \rho^4)^{-m} (1 - \rho^{2m})^2` for `|ρ| < 1` and
`1 \le m`. -/
theorem det_cyclePrecisionMatrix_eq {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ} (hm : 1 ≤ m) :
    (cyclePrecisionMatrix ρ m).det =
      (1 - ρ ^ 4) ^ (-m : ℤ) * (1 - ρ ^ (2 * m)) ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith [abs_lt.1 hρ]
  have h1m4 : 1 - ρ ^ 4 ≠ 0 := by nlinarith [sq_nonneg ρ]
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hε : IsPrimitiveRoot ε m := Complex.isPrimitiveRoot_exp m hm0
  have heig : ∀ k : Fin m,
      Polynomial.aeval (ε ^ (k : ℕ)) (Matrix.circulantPoly (cyclePrecisionRow ρ m)) =
        (((1 + ρ ^ 4 - 2 * ρ ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) / m)) /
          (1 - ρ ^ 4) : ℝ) : ℂ) := by
    intro k
    rw [Matrix.aeval_circulantPoly]
    set z : ℂ := ε ^ (k : ℕ)
    have hzm : z ^ m = 1 := by
      dsimp [z]
      rw [← pow_mul, mul_comm (k : ℕ) m, pow_mul, hε.pow_eq_one, one_pow]
    have hsum_ite : ∀ c : Fin m,
        (∑ j : Fin m, (if j = c then (1 : ℂ) else 0) * z ^ (j : ℕ)) = z ^ (c : ℕ) := fun c => by
      rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj
        simp only [hj, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hexpand :
        (∑ j : Fin m, (algebraMap ℝ ℂ (cyclePrecisionRow ρ m j)) * z ^ (j : ℕ)) =
          1 - ((ρ ^ 2 / (1 - ρ ^ 4) : ℝ) : ℂ) *
            (-2 * (ρ : ℂ) ^ 2 + z ^ ((1 : Fin m) : ℕ) + z ^ (((-1 : Fin m) : ℕ))) := by
      have hite_c : ∀ P : Prop, [Decidable P] →
          algebraMap ℝ ℂ (if P then (1 : ℝ) else 0) = if P then (1 : ℂ) else 0 := by
        intro P _
        split_ifs <;> simp
      have hterm : ∀ j : Fin m,
          (algebraMap ℝ ℂ (cyclePrecisionRow ρ m j)) * z ^ (j : ℕ) =
            (if j = 0 then (1 : ℂ) else 0) * z ^ (j : ℕ) -
              ((ρ ^ 2 / (1 - ρ ^ 4) : ℝ) : ℂ) *
                ((-2 * (ρ : ℂ) ^ 2) * ((if j = 0 then (1 : ℂ) else 0) * z ^ (j : ℕ)) +
                  (if j = 1 then (1 : ℂ) else 0) * z ^ (j : ℕ) +
                  (if j = -1 then (1 : ℂ) else 0) * z ^ (j : ℕ)) := by
        intro j
        rw [cyclePrecisionRow_apply_neZero]
        simp only [Complex.coe_algebraMap, map_sub, map_mul, map_neg, map_add, map_pow,
          map_ofNat, hite_c]
        ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_ite 0, hsum_ite 1, hsum_ite (-1), Fin.val_zero, pow_zero, mul_one]
    have hz1 : z ^ ((1 : Fin m) : ℕ) = z := by
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        simp [z]
      · simp [Nat.mod_eq_of_lt hm_gt]
    have hzm1 : z ^ (((-1 : Fin m) : ℕ)) = z⁻¹ := by
      have hmul : z ^ (((-1 : Fin m) : ℕ)) * z = 1 := by
        calc
          z ^ (((-1 : Fin m) : ℕ)) * z
            = z ^ (((-1 : Fin m) : ℕ)) * z ^ ((1 : Fin m) : ℕ) := by rw [hz1]
          _ = z ^ ((((-1 : Fin m) + 1 : Fin m) : ℕ)) :=
              (pow_val_add_of_pow_eq_one hzm (-1) 1).symm
          _ = 1 := by simp
      exact (inv_eq_of_mul_eq_one_left hmul).symm
    have hcos_c : z + z⁻¹ = 2 * (Real.cos (2 * Real.pi * (k : ℝ) / m) : ℂ) := by
      have hzk : z = Complex.exp (((2 * Real.pi * (k : ℝ) / m : ℝ) : ℂ) * Complex.I) := by
        dsimp [z, ε]
        rw [← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast]
        ring
      have hzk_inv : z⁻¹ =
          Complex.exp (-(((2 * Real.pi * (k : ℝ) / m : ℝ) : ℂ) * Complex.I)) := by
        rw [hzk, ← Complex.exp_neg]
      rw [hzk_inv, hzk, Complex.ofReal_cos, Complex.cos, ← neg_mul]
      ring
    rw [hexpand, hz1, hzm1, add_assoc, hcos_c]
    have h1m4_c : (1 - (ρ : ℂ) ^ 4) ≠ 0 := by exact_mod_cast h1m4
    push_cast
    field_simp
    ring
  have hdet_c :
      ((cyclePrecisionMatrix ρ m).det : ℂ) =
        (((1 - ρ ^ 4) ^ (-m : ℤ) * (1 - ρ ^ (2 * m)) ^ 2 : ℝ) : ℂ) := by
    rw [cyclePrecisionMatrix_eq_rowCirculant]
    have halg := Matrix.algebraMap_det_rowCirculant_eq_prod_aeval (K := ℝ) (L := ℂ) hε
      (cyclePrecisionRow ρ m)
    change ((Matrix.rowCirculant (cyclePrecisionRow ρ m)).det : ℂ) = _ at halg
    rw [halg]
    simp_rw [heig]
    have hprod_r :
        (∏ k : Fin m, (1 + ρ ^ 4 - 2 * ρ ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) / m)) /
          (1 - ρ ^ 4)) =
          (1 - ρ ^ 4) ^ (-m : ℤ) * (1 - ρ ^ (2 * m)) ^ 2 := by
      have hdiv :
          (∏ k : Fin m, (1 + ρ ^ 4 - 2 * ρ ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) / m)) /
            (1 - ρ ^ 4)) =
            (∏ k : Fin m, (1 + ρ ^ 4 - 2 * ρ ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) / m))) *
              (1 - ρ ^ 4)⁻¹ ^ m := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin m]
      have hcos_prod :
          (∏ k : Fin m, (1 + ρ ^ 4 - 2 * ρ ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) / m))) =
            (1 - ρ ^ (2 * m)) ^ 2 := by
        have h := prod_one_add_sq_sub_two_mul_cos_eq hm (ρ ^ 2)
        have hsq : (ρ ^ 2) ^ 2 = ρ ^ 4 := by ring
        have hpow : (ρ ^ 2) ^ m = ρ ^ (2 * m) := by rw [← pow_mul]
        rwa [hsq, hpow] at h
      rw [hdiv, hcos_prod, mul_comm, inv_pow, ← zpow_natCast (1 - ρ ^ 4) m, ← zpow_neg]
    rw [← Complex.ofReal_prod, hprod_r]
  exact Complex.ofReal_injective hdet_c

/-- Entrywise `Matrix.of` form of `det_cyclePrecisionMatrix_eq`. -/
theorem det_cyclePrecisionMatrix_of_eq {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ} [NeZero m]
    (hm : 1 ≤ m) :
    (Matrix.of fun i j : Fin m =>
      (if i = j then 1 else 0) -
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
            (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))).det =
      (1 - ρ ^ 4) ^ (-m : ℤ) * (1 - ρ ^ (2 * m)) ^ 2 := by
  have heq : (Matrix.of fun i j : Fin m =>
      (if i = j then 1 else 0) -
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
            (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))) =
      cyclePrecisionMatrix ρ m := by
    ext i j
    rw [Matrix.of_apply, cyclePrecisionMatrix_apply_neZero]
  rw [heq]
  exact det_cyclePrecisionMatrix_eq hρ hm

/-- Hellinger cycle affinity lower bound for `|ρ| < 1` and `m ≥ 2`. -/
theorem hellinger_cycle_affinity_bound {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ} (hm : 2 ≤ m) :
    let u := Real.sqrt (1 - ρ ^ 2)
    let a := (1 - u) / (1 + u)
    (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) ≤
      ((1 + u) ^ (2 * m) / (4 ^ m * (1 - ρ ^ 2) ^ m)) * (1 - a ^ m) ^ 2 := by
  intro u a
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hu_pos : 0 < u := Real.sqrt_pos.mpr h1m2
  have hu_le : u ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg ρ]⟩
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
  let x : ℝ := (1 + u) / (2 * Real.sqrt u)
  let y : ℝ := (1 - u) / (2 * Real.sqrt u)
  have hy_nonneg : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have hy_le_x : y ≤ x := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hxy_sq : x ^ 2 - y ^ 2 = 1 := by
    dsimp [x, y]
    have hden : 2 * Real.sqrt u ≠ 0 := by positivity
    field_simp
    rw [hsu_sq]
    ring
  have hx_ge_one : 1 ≤ x := by
    have hx_pos : 0 < x := by positivity
    nlinarith [sq_nonneg (x - 1)]
  have hm_eq : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
  have hdiff_ge_one : 1 ≤ x ^ m - y ^ m := by
    have hdecomp : x ^ m - y ^ m =
        x ^ (m - 2) * (x ^ 2 - y ^ 2) + y ^ 2 * (x ^ (m - 2) - y ^ (m - 2)) := by
      (conv_lhs => rw [hm_eq, pow_add, pow_add])
      ring
    have h1 : 1 ≤ x ^ (m - 2) := one_le_pow₀ hx_ge_one
    have h2 : 0 ≤ y ^ 2 * (x ^ (m - 2) - y ^ (m - 2)) :=
      mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (pow_le_pow_left₀ hy_nonneg hy_le_x (m - 2)))
    rw [hdecomp, hxy_sq, mul_one]
    linarith
  have hsq_ge_one : 1 ≤ (x ^ m - y ^ m) ^ 2 := by nlinarith
  have hy_eq : y = a * x := by
    dsimp [x, y, a]
    have h1pu : 1 + u ≠ 0 := by positivity
    have hden : 2 * Real.sqrt u ≠ 0 := by positivity
    field_simp
  have hx2m : x ^ (2 * m) = (1 + u) ^ (2 * m) / (4 ^ m * u ^ m) := by
    dsimp [x]
    rw [div_pow, mul_pow, pow_mul 2 2 m, show (2 : ℝ) ^ 2 = 4 from by norm_num]
    congr 2
    rw [pow_mul, hsu_sq]
  have hid :
      ((1 + u) ^ (2 * m) / (4 ^ m * (1 - ρ ^ 2) ^ m)) * (1 - a ^ m) ^ 2 =
        (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) * (x ^ m - y ^ m) ^ 2 := by
    have hxy_m : (x ^ m - y ^ m) ^ 2 = x ^ (2 * m) * (1 - a ^ m) ^ 2 := by
      rw [hy_eq, mul_pow]
      calc
        (x ^ m - a ^ m * x ^ m) ^ 2 = (x ^ m * (1 - a ^ m)) ^ 2 := by ring
        _ = (x ^ m) ^ 2 * (1 - a ^ m) ^ 2 := by ring
        _ = x ^ (2 * m) * (1 - a ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2]
    have hurpow : u ^ m / (1 - ρ ^ 2) ^ m = (1 - ρ ^ 2) ^ (-(m : ℝ) / 2) := by
      have hu_rpow : u = (1 - ρ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (1 - ρ ^ 2)
      rw [hu_rpow, ← Real.rpow_natCast ((1 - ρ ^ 2) ^ (1 / 2 : ℝ)) m,
        ← Real.rpow_mul h1m2.le, ← Real.rpow_natCast (1 - ρ ^ 2) m,
        ← Real.rpow_sub h1m2]
      congr 1
      ring
    rw [hxy_m, hx2m, ← hurpow]
    have h1m2_ne : (1 - ρ ^ 2) ^ m ≠ 0 := (pow_pos h1m2 m).ne'
    have hu_ne : u ^ m ≠ 0 := (pow_pos hu_pos m).ne'
    have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hid]
  exact le_mul_of_one_le_right (by positivity) hsq_ge_one

end Papers.arxiv_2206_12011

end
