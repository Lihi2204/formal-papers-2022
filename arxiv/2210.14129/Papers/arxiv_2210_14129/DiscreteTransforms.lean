module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, Ignacio Muga,
   "A Deep Fourier Residual Method for solving PDEs using Neural Networks", arXiv:2210.14129v1,
   https://arxiv.org/abs/2210.14129v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14129.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Discrete Cosine/Sine Transforms and Midpoint Quadrature

This module proves the algebraic and quadrature properties of the type-II and type-IV Discrete
Cosine and Sine Transforms (DCT-II, DCT-IV, DST-II, DST-IV) used in the Deep Fourier Residual
(DFR) method (Appendix B, Section 3.3.1, and Section 3.4 of `arXiv:2210.14129v1`), under standard
Lean axioms.

## Contents

* Involution and symmetry properties of the sign matrix `D` (`signDiag`) and reversal matrix `J`
  (`revMatrix`).
* Intertwining relations `S^{II}_N = J C^{II}_N D` and `S^{IV}_N = J C^{IV}_N D`.
* Orthogonality (`M * Mᵀ = 1`, `Mᵀ * M = 1`, `M⁻¹ = Mᵀ`) of all four transform matrices
  `dctII`, `dctIV`, `dstII`, and `dstIV`.
* Equivalence of the discrete transform quadrature functionals with the `N`-point midpoint rule,
  and exactness of the midpoint rule on products of low-frequency 1D Laplacian eigenfunctions.
* Exact boundary evaluation of the Dirichlet–Neumann eigenfunctions at `x = π`.
-/

public section

namespace Papers.arxiv_2210_14129

open scoped Matrix

/-! ### Properties of the sign matrix `D` and reversal matrix `J` -/

/-- The alternating-sign diagonal matrix `signDiag N` is symmetric. -/
theorem signDiag_transpose (N : ℕ) : (signDiag N)ᵀ = signDiag N := by
  ext j k
  simp only [Matrix.transpose_apply, signDiag_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The alternating-sign diagonal matrix `signDiag N` is an involution (`D² = I`). -/
theorem signDiag_mul_self (N : ℕ) : signDiag N * signDiag N = 1 := by
  ext j k
  simp only [Matrix.mul_apply, signDiag_apply, Matrix.one_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · subst h
    rw [← mul_pow]
    norm_num
  · simp

/-- The order-reversal matrix `revMatrix N` is symmetric. -/
theorem revMatrix_transpose (N : ℕ) : (revMatrix N)ᵀ = revMatrix N := by
  ext j k
  simp only [Matrix.transpose_apply, revMatrix_apply]
  have hiff : j = k.rev ↔ k = j.rev := by
    constructor <;> rintro rfl <;> simp
  simp [hiff]

/-- The order-reversal matrix `revMatrix N` is an involution (`J² = I`). -/
theorem revMatrix_mul_self (N : ℕ) : revMatrix N * revMatrix N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revMatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i.rev]
  · simp [eq_comm]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplying a vector by `revMatrix N` reverses its entries: `(J y)_k = y_{N - 1 - k}`. -/
theorem revMatrix_mulVec {N : ℕ} (y : Fin N → ℝ) (k : Fin N) :
    (revMatrix N).mulVec y k = y k.rev := by
  simp [Matrix.mulVec, dotProduct, revMatrix_apply]

/-! ### Intertwining identities `S^X_N = J C^X_N D` -/

private theorem revMatrix_mul_mul_signDiag_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (k n : Fin N) :
    (revMatrix N * M * signDiag N) k n = M k.rev n * (-1 : ℝ) ^ n.1 := by
  have h1 : ∀ j : Fin N, (revMatrix N * M) k j = M k.rev j := fun j => by
    simp [Matrix.mul_apply, revMatrix_apply]
  simp [Matrix.mul_apply, h1, signDiag_apply]

private theorem cos_nat_mul_pi_add_pi_div_two_sub_mul_neg_one_pow (n : ℕ) (θ : ℝ) :
    Real.cos ((n : ℝ) * Real.pi + Real.pi / 2 - θ) * (-1 : ℝ) ^ n = Real.sin θ := by
  have h1 : (n : ℝ) * Real.pi + Real.pi / 2 - θ = (Real.pi / 2 - θ) + (n : ℝ) * Real.pi := by
    ring
  rw [h1, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub, mul_right_comm, ← mul_pow]
  norm_num

private theorem dctIIWeight_rev {N : ℕ} (k : Fin N) : dctIIWeight N k.rev = dstIIWeight N k := by
  rw [dctIIWeight_def, dstIIWeight_def, Fin.val_rev]
  have hiff : N - (k.1 + 1) = 0 ↔ k.1 = N - 1 := by omega
  simp [hiff]

/-- Intertwining identity relating the type-II DST and DCT matrices: `S^{II}_N = J C^{II}_N D`. -/
theorem dstII_eq_rev_mul_dctII_mul_signDiag (N : ℕ) :
    dstII N = revMatrix N * dctII N * signDiag N := by
  ext k n
  rw [revMatrix_mul_mul_signDiag_apply, dstII_apply, dctII_apply, dctIIWeight_rev,
    mul_assoc (Real.sqrt (2 / (N : ℝ)) * dstIIWeight N k)]
  congr 1
  have hrev : (k.rev.1 : ℝ) = (N : ℝ) - ((k.1 : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub k.2, Nat.cast_succ]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have hang :
      Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (k.rev.1 : ℝ) =
        (n.1 : ℝ) * Real.pi + Real.pi / 2 -
          Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1) := by
    rw [hrev]
    field_simp [hN]
  rw [hang, cos_nat_mul_pi_add_pi_div_two_sub_mul_neg_one_pow]

/-- Intertwining identity relating the type-IV DST and DCT matrices: `S^{IV}_N = J C^{IV}_N D`. -/
theorem dstIV_eq_rev_mul_dctIV_mul_signDiag (N : ℕ) :
    dstIV N = revMatrix N * dctIV N * signDiag N := by
  ext k n
  rw [revMatrix_mul_mul_signDiag_apply, dstIV_apply, dctIV_apply,
    mul_assoc (Real.sqrt (2 / (N : ℝ)))]
  congr 1
  have hrev : (k.rev.1 : ℝ) + 1 / 2 = (N : ℝ) - ((k.1 : ℝ) + 1 / 2) := by
    rw [Fin.val_rev, Nat.cast_sub k.2, Nat.cast_succ]
    ring
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have hang :
      Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.rev.1 : ℝ) + 1 / 2) =
        (n.1 : ℝ) * Real.pi + Real.pi / 2 -
          Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2) := by
    rw [hrev]
    field_simp [hN]
  rw [hang, cos_nat_mul_pi_add_pi_div_two_sub_mul_neg_one_pow]

/-! ### Trigonometric orthogonality sum and orthogonality of DCT/DST matrices -/

private theorem div_ofReal_mul_I_re (a b : ℝ) :
    ((a : ℂ) / ((b : ℂ) * Complex.I)).re = 0 := by
  simp [Complex.div_re]

private theorem sum_cos_midpoint_eq_zero {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm0 : m ≠ 0) (hm1 : -(2 * (N : ℤ)) < m) (hm2 : m < 2 * (N : ℤ)) :
    ∑ n : Fin N, Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (m : ℝ)) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set θ : ℝ := Real.pi * (m : ℝ) / (N : ℝ)
  set w : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw2 : w * w = z := by
    dsimp [w, z]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨q, hq⟩
    have hq' : (θ : ℂ) = (q : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc
        (θ : ℂ) * Complex.I = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
        _ = (q : ℂ) * (2 * Real.pi) * Complex.I := by ring
    have hqR : θ = (q : ℝ) * (2 * Real.pi) := by exact_mod_cast hq'
    have hmR : (m : ℝ) = (2 * (N : ℤ) * q : ℤ) := by
      push_cast
      have hmul : Real.pi * (m : ℝ) = (q : ℝ) * (2 * Real.pi) * (N : ℝ) := by
        dsimp [θ] at hqR
        exact (div_eq_iff hN0).mp hqR
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hmZ : m = 2 * (N : ℤ) * q := by exact_mod_cast hmR
    have hq0 : q = 0 := by
      by_contra hqne
      have h2N : (0 : ℤ) < 2 * (N : ℤ) := by positivity
      rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith
    rw [hq0, mul_zero] at hmZ
    exact hm0 hmZ
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hsum_re :
      ∑ n : Fin N, Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (m : ℝ)) =
        (∑ n ∈ Finset.range N, w * z ^ n).re := by
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hexp :
        w * z ^ n.1 =
          Complex.exp (((Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (m : ℝ) : ℝ) : ℂ) *
            Complex.I) := by
      dsimp [w, z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      dsimp [θ]
      push_cast
      field_simp [hN0C]
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [hsum_re, ← Finset.mul_sum, geom_sum_eq hz_ne]
  have hzN : z ^ N = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
    dsimp [z, θ]
    rw [← Complex.exp_nat_mul]
    have harg :
        (N : ℂ) * (((Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      field_simp [hN0C]
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [Complex.ofReal_zpow]
    norm_num
  have hwm : w - w⁻¹ = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp [w]
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hwm_ne : w - w⁻¹ ≠ 0 := by
    intro h0
    apply hz_ne
    have hsub : w * w - 1 = 0 := by
      calc
        w * w - 1 = w * w - w * w⁻¹ := by rw [mul_inv_cancel₀ hw_ne]
        _ = w * (w - w⁻¹) := by rw [mul_sub]
        _ = 0 := by rw [h0, mul_zero]
    rw [hw2] at hsub
    exact sub_eq_zero.mp hsub
  have hfrac : w * ((z ^ N - 1) / (z - 1)) = (z ^ N - 1) / (w - w⁻¹) := by
    have hden : z - 1 = w * (w - w⁻¹) := by
      rw [mul_sub, hw2, mul_inv_cancel₀ hw_ne]
    rw [hden]
    field_simp [hw_ne, hwm_ne]
  rw [hfrac, hzN, hwm]
  have hnum : (((-1 : ℝ) ^ m : ℝ) : ℂ) - 1 = ((((-1 : ℝ) ^ m - 1 : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hnum]
  exact div_ofReal_mul_I_re _ _

private theorem sum_cos_mul_cos_midpoint {N : ℕ} (a b : ℝ) :
    ∑ n : Fin N,
        Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * a) *
          Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * b) =
      (1 / 2) *
        ((∑ n : Fin N, Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (a - b))) +
          (∑ n : Fin N, Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (a + b)))) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  set t : ℝ := Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2)
  have hsub : t * (a - b) = t * a - t * b := by ring
  have hadd : t * (a + b) = t * a + t * b := by ring
  rw [hsub, hadd]
  linarith [Real.cos_sub (t * a) (t * b), Real.cos_add (t * a) (t * b)]

/-- The rows of `dctII N` are orthonormal: `C^{II}_N (C^{II}_N)ᵀ = I`. -/
theorem dctII_mul_transpose (N : ℕ) : dctII N * (dctII N)ᵀ = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext j k; exact Fin.elim0 j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dctII_apply, Matrix.one_apply]
  have hfac :
      ∑ n : Fin N,
          Real.sqrt (2 / (N : ℝ)) * dctIIWeight N j *
              Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (j.1 : ℝ)) *
            (Real.sqrt (2 / (N : ℝ)) * dctIIWeight N k *
              Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (k.1 : ℝ))) =
        (2 / (N : ℝ)) * dctIIWeight N j * dctIIWeight N k *
          ∑ n : Fin N,
            Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (j.1 : ℝ)) *
              Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (k.1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hsq : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    linear_combination
      (dctIIWeight N j * dctIIWeight N k *
        Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (j.1 : ℝ)) *
        Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (k.1 : ℝ))) * hsq
  rw [hfac, sum_cos_mul_cos_midpoint]
  have hdiff :
      ∑ n : Fin N, Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((j.1 : ℝ) - (k.1 : ℝ))) =
        if j = k then (N : ℝ) else 0 := by
    split_ifs with hjk
    · subst hjk
      simp [Finset.sum_const, Finset.card_univ]
    · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      have hj := j.2; have hk := k.2
      simpa [Int.cast_sub] using
        sum_cos_midpoint_eq_zero hN (m := (j.1 : ℤ) - (k.1 : ℤ))
          (by omega) (by omega) (by omega)
  have hsum :
      ∑ n : Fin N, Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((j.1 : ℝ) + (k.1 : ℝ))) =
        if j.1 = 0 ∧ k.1 = 0 then (N : ℝ) else 0 := by
    split_ifs with h0
    · rcases h0 with ⟨hj0, hk0⟩
      simp [hj0, hk0, Finset.sum_const, Finset.card_univ]
    · have hj := j.2; have hk := k.2
      simpa [Int.cast_add] using
        sum_cos_midpoint_eq_zero hN (m := (j.1 : ℤ) + (k.1 : ℤ))
          (by omega) (by omega) (by omega)
  rw [hdiff, hsum]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j.1 = 0
    · simp only [↓reduceIte, hj0, and_self, dctIIWeight_def]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hN0, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hsq2]
    · simp only [↓reduceIte, hj0, false_and, dctIIWeight_def]
      field_simp [hN0]
      ring
  · have hnot0 : ¬(j.1 = 0 ∧ k.1 = 0) := fun ⟨hj0, hk0⟩ => hjk (Fin.ext (hj0.trans hk0.symm))
    simp [hjk, hnot0]

/-- The rows of `dctIV N` are orthonormal: `C^{IV}_N (C^{IV}_N)ᵀ = I`. -/
theorem dctIV_mul_transpose (N : ℕ) : dctIV N * (dctIV N)ᵀ = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext j k; exact Fin.elim0 j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dctIV_apply, Matrix.one_apply]
  have hfac :
      ∑ n : Fin N,
          Real.sqrt (2 / (N : ℝ)) *
              Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((j.1 : ℝ) + 1 / 2)) *
            (Real.sqrt (2 / (N : ℝ)) *
              Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2))) =
        (2 / (N : ℝ)) *
          ∑ n : Fin N,
            Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((j.1 : ℝ) + 1 / 2)) *
              Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hsq : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    linear_combination
      (Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((j.1 : ℝ) + 1 / 2)) *
        Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2))) * hsq
  rw [hfac, sum_cos_mul_cos_midpoint]
  have hsub : ((j.1 : ℝ) + 1 / 2) - ((k.1 : ℝ) + 1 / 2) = (j.1 : ℝ) - (k.1 : ℝ) := by ring
  have hadd : ((j.1 : ℝ) + 1 / 2) + ((k.1 : ℝ) + 1 / 2) = ((j.1 : ℤ) + (k.1 : ℤ) + 1 : ℤ) := by
    push_cast; ring
  rw [hsub, hadd]
  have hj := j.2; have hk := k.2
  have hsum0 :
      ∑ n : Fin N,
        Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (((j.1 : ℤ) + (k.1 : ℤ) + 1 : ℤ) : ℝ)) =
          0 :=
    sum_cos_midpoint_eq_zero hN (by omega) (by omega) (by omega)
  rw [hsum0, add_zero]
  split_ifs with hjk
  · subst hjk
    simp only [sub_self, mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hN0]
  · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    have hdiff0 :
        ∑ n : Fin N,
          Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((j.1 : ℝ) - (k.1 : ℝ))) = 0 := by
      simpa [Int.cast_sub] using
        sum_cos_midpoint_eq_zero hN (m := (j.1 : ℤ) - (k.1 : ℤ))
          (by omega) (by omega) (by omega)
    rw [hdiff0]
    ring

private theorem rev_mul_orth_mul_signDiag_mul_transpose {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M * Mᵀ = 1) :
    (revMatrix N * M * signDiag N) * (revMatrix N * M * signDiag N)ᵀ = 1 := by
  calc
    (revMatrix N * M * signDiag N) * (revMatrix N * M * signDiag N)ᵀ
        = revMatrix N * M * signDiag N * ((signDiag N)ᵀ * (Mᵀ * (revMatrix N)ᵀ)) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = revMatrix N * M * (signDiag N * signDiag N) * Mᵀ * revMatrix N := by
            rw [signDiag_transpose, revMatrix_transpose]
            simp only [Matrix.mul_assoc]
    _ = revMatrix N * (M * Mᵀ) * revMatrix N := by
            rw [signDiag_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = revMatrix N * revMatrix N := by rw [hM, Matrix.mul_one]
    _ = 1 := revMatrix_mul_self N

/-- The rows of `dstII N` are orthonormal: `S^{II}_N (S^{II}_N)ᵀ = I`. -/
theorem dstII_mul_transpose (N : ℕ) : dstII N * (dstII N)ᵀ = 1 := by
  rw [dstII_eq_rev_mul_dctII_mul_signDiag]
  exact rev_mul_orth_mul_signDiag_mul_transpose (dctII_mul_transpose N)

/-- The rows of `dstIV N` are orthonormal: `S^{IV}_N (S^{IV}_N)ᵀ = I`. -/
theorem dstIV_mul_transpose (N : ℕ) : dstIV N * (dstIV N)ᵀ = 1 := by
  rw [dstIV_eq_rev_mul_dctIV_mul_signDiag]
  exact rev_mul_orth_mul_signDiag_mul_transpose (dctIV_mul_transpose N)

/-- The columns of `dctII N` are orthonormal: `(C^{II}_N)ᵀ C^{II}_N = I`. -/
theorem transpose_mul_dctII (N : ℕ) : (dctII N)ᵀ * dctII N = 1 :=
  mul_eq_one_comm.mp (dctII_mul_transpose N)

/-- The columns of `dctIV N` are orthonormal: `(C^{IV}_N)ᵀ C^{IV}_N = I`. -/
theorem transpose_mul_dctIV (N : ℕ) : (dctIV N)ᵀ * dctIV N = 1 :=
  mul_eq_one_comm.mp (dctIV_mul_transpose N)

/-- The columns of `dstII N` are orthonormal: `(S^{II}_N)ᵀ S^{II}_N = I`. -/
theorem transpose_mul_dstII (N : ℕ) : (dstII N)ᵀ * dstII N = 1 :=
  mul_eq_one_comm.mp (dstII_mul_transpose N)

/-- The columns of `dstIV N` are orthonormal: `(S^{IV}_N)ᵀ S^{IV}_N = I`. -/
theorem transpose_mul_dstIV (N : ℕ) : (dstIV N)ᵀ * dstIV N = 1 :=
  mul_eq_one_comm.mp (dstIV_mul_transpose N)

/-- `dctII N` is orthogonal: `(C^{II}_N)⁻¹ = (C^{II}_N)ᵀ`. -/
theorem dctII_inv_eq_transpose (N : ℕ) : (dctII N)⁻¹ = (dctII N)ᵀ :=
  Matrix.inv_eq_right_inv (dctII_mul_transpose N)

/-- `dctIV N` is orthogonal: `(C^{IV}_N)⁻¹ = (C^{IV}_N)ᵀ`. -/
theorem dctIV_inv_eq_transpose (N : ℕ) : (dctIV N)⁻¹ = (dctIV N)ᵀ :=
  Matrix.inv_eq_right_inv (dctIV_mul_transpose N)

/-- `dstII N` is orthogonal: `(S^{II}_N)⁻¹ = (S^{II}_N)ᵀ`. -/
theorem dstII_inv_eq_transpose (N : ℕ) : (dstII N)⁻¹ = (dstII N)ᵀ :=
  Matrix.inv_eq_right_inv (dstII_mul_transpose N)

/-- `dstIV N` is orthogonal: `(S^{IV}_N)⁻¹ = (S^{IV}_N)ᵀ`. -/
theorem dstIV_inv_eq_transpose (N : ℕ) : (dstIV N)⁻¹ = (dstIV N)ᵀ :=
  Matrix.inv_eq_right_inv (dstIV_mul_transpose N)

/-! ### Midpoint quadrature identities and low-frequency exactness -/

private theorem pi_div_sqrt_two_mul_sqrt_two_div {N : ℕ} (hN : 0 < N) :
    Real.pi / Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = Real.pi / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hNs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
  field_simp [h2, hNs]
  rw [Real.sq_sqrt hNpos.le]

private theorem midpoint_angle_eq {N : ℕ} (hN : 0 < N) (n : Fin N) (α : ℝ) :
    Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * α = α * midpointNode N n := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [midpointNode_def]
  field_simp [hN0]

/-- For non-endpoint modes `k.1 ≠ N - 1`, `quadDSTII` equals the `N`-point midpoint rule for
`x ↦ g x * sin ((k + 1) x)`. -/
theorem quadDSTII_eq_midpointRule {N : ℕ} (hN : 0 < N) (k : Fin N) (hk : k.1 ≠ N - 1)
    (g : ℝ → ℝ) :
    quadDSTII N k g = midpointRule N (fun x => g x * Real.sin (((k.1 : ℝ) + 1) * x)) := by
  rw [quadDSTII_def, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dstII_apply, dstIIWeight_def, ite_eq_right_iff.mpr (fun h => absurd h hk), mul_one,
    midpoint_angle_eq hN n]
  linear_combination
    (g (midpointNode N n) * Real.sin (((k.1 : ℝ) + 1) * midpointNode N n)) *
      pi_div_sqrt_two_mul_sqrt_two_div hN

/-- At the highest mode `k.1 = N - 1`, `quadDSTII` equals `1 / √2` times the `N`-point midpoint
rule for `x ↦ g x * sin (N x)`. -/
theorem quadDSTII_last_eq_midpointRule {N : ℕ} (hN : 0 < N) (k : Fin N) (hk : k.1 = N - 1)
    (g : ℝ → ℝ) :
    quadDSTII N k g =
      (1 / Real.sqrt 2) * midpointRule N (fun x => g x * Real.sin ((N : ℝ) * x)) := by
  have hkN : (k.1 : ℝ) + 1 = (N : ℝ) := by
    rw [hk, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    ring
  rw [quadDSTII_def, midpointRule_def, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dstII_apply, dstIIWeight_def, ite_eq_left_iff.mpr (fun h => absurd hk h), hkN,
    midpoint_angle_eq hN n]
  linear_combination
    ((1 / Real.sqrt 2) * g (midpointNode N n) * Real.sin ((N : ℝ) * midpointNode N n)) *
      pi_div_sqrt_two_mul_sqrt_two_div hN

/-- `quadDSTIV` equals the `N`-point midpoint rule for `x ↦ g x * sin ((k + 1/2) x)`. -/
theorem quadDSTIV_eq_midpointRule {N : ℕ} (hN : 0 < N) (k : Fin N) (g : ℝ → ℝ) :
    quadDSTIV N k g = midpointRule N (fun x => g x * Real.sin (((k.1 : ℝ) + 1 / 2) * x)) := by
  rw [quadDSTIV_def, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dstIV_apply, midpoint_angle_eq hN n]
  linear_combination
    (g (midpointNode N n) * Real.sin (((k.1 : ℝ) + 1 / 2) * midpointNode N n)) *
      pi_div_sqrt_two_mul_sqrt_two_div hN

/-- `quadDCTIV` equals the `N`-point midpoint rule for `x ↦ g x * cos ((k + 1/2) x)`. -/
theorem quadDCTIV_eq_midpointRule {N : ℕ} (hN : 0 < N) (k : Fin N) (g : ℝ → ℝ) :
    quadDCTIV N k g = midpointRule N (fun x => g x * Real.cos (((k.1 : ℝ) + 1 / 2) * x)) := by
  rw [quadDCTIV_def, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dctIV_apply, midpoint_angle_eq hN n]
  linear_combination
    (g (midpointNode N n) * Real.cos (((k.1 : ℝ) + 1 / 2) * midpointNode N n)) *
      pi_div_sqrt_two_mul_sqrt_two_div hN

/-- For nonzero modes `k.1 ≠ 0`, `quadDCTII` equals the `N`-point midpoint rule for
`x ↦ g x * cos (k x)`. -/
theorem quadDCTII_eq_midpointRule {N : ℕ} (hN : 0 < N) (k : Fin N) (hk : k.1 ≠ 0) (g : ℝ → ℝ) :
    quadDCTII N k g = midpointRule N (fun x => g x * Real.cos ((k.1 : ℝ) * x)) := by
  rw [quadDCTII_def, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dctII_apply, dctIIWeight_def, ite_eq_right_iff.mpr (fun h => absurd h hk), mul_one,
    midpoint_angle_eq hN n]
  linear_combination
    (g (midpointNode N n) * Real.cos ((k.1 : ℝ) * midpointNode N n)) *
      pi_div_sqrt_two_mul_sqrt_two_div hN

/-- At the zero mode `k.1 = 0`, `quadDCTII` equals `1 / √2` times the `N`-point midpoint rule for
`g`. -/
theorem quadDCTII_zero_eq_midpointRule {N : ℕ} (hN : 0 < N) (k : Fin N) (hk : k.1 = 0)
    (g : ℝ → ℝ) :
    quadDCTII N k g = (1 / Real.sqrt 2) * midpointRule N g := by
  rw [quadDCTII_def, midpointRule_def, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dctII_apply, dctIIWeight_def, ite_eq_left_iff.mpr (fun h => absurd hk h), hk,
    Nat.cast_zero, mul_zero, Real.cos_zero, mul_one]
  linear_combination
    ((1 / Real.sqrt 2) * g (midpointNode N n)) * pi_div_sqrt_two_mul_sqrt_two_div hN

private theorem pi_div_N_mul_sqrt_two_div_pi_sq {N : ℕ} (hN : 0 < N) :
    Real.pi / (N : ℝ) * (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) =
      Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
  field_simp [hpi.ne', hNpos.ne']

/-- Exactness of the `N`-point midpoint rule on products of Dirichlet–Dirichlet eigenfunctions
with frequencies `1 ≤ j + 1, k + 1 ≤ N - 1`. -/
theorem midpointRule_basis1D_dd_exact {N : ℕ} (hN : 0 < N) (j k : Fin N)
    (hj : j.1 < N - 1) (hk : k.1 < N - 1) :
    midpointRule N
        (fun x => basis1D .dirichletDirichlet (j.1 + 1) x *
          basis1D .dirichletDirichlet (k.1 + 1) x) =
      if j = k then 1 else 0 := by
  have hjk := congr_fun (congr_fun (dstII_mul_transpose N) j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
  rw [← hjk, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [basis1D_dd, basis1D_dd, dstII_apply, dstII_apply, dstIIWeight_def, dstIIWeight_def,
    ite_eq_right_iff.mpr (fun h => absurd h hj.ne), ite_eq_right_iff.mpr (fun h => absurd h hk.ne),
    mul_one, midpoint_angle_eq hN n, midpoint_angle_eq hN n]
  push_cast
  linear_combination
    (Real.sin (((j.1 : ℝ) + 1) * midpointNode N n) *
      Real.sin (((k.1 : ℝ) + 1) * midpointNode N n)) *
      pi_div_N_mul_sqrt_two_div_pi_sq hN

/-- Exactness of the `N`-point midpoint rule on products of Dirichlet–Neumann eigenfunctions
with frequencies `1 ≤ j + 1, k + 1 ≤ N`. -/
theorem midpointRule_basis1D_dn_exact {N : ℕ} (hN : 0 < N) (j k : Fin N) :
    midpointRule N
        (fun x => basis1D .dirichletNeumann (j.1 + 1) x *
          basis1D .dirichletNeumann (k.1 + 1) x) =
      if j = k then 1 else 0 := by
  have hjk := congr_fun (congr_fun (dstIV_mul_transpose N) j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
  rw [← hjk, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [basis1D_dn, basis1D_dn, dstIV_apply, dstIV_apply,
    midpoint_angle_eq hN n, midpoint_angle_eq hN n]
  have h1 : ((j.1 + 1 : ℕ) : ℝ) - 1 / 2 = (j.1 : ℝ) + 1 / 2 := by push_cast; ring
  have h2 : ((k.1 + 1 : ℕ) : ℝ) - 1 / 2 = (k.1 : ℝ) + 1 / 2 := by push_cast; ring
  rw [h1, h2]
  linear_combination
    (Real.sin (((j.1 : ℝ) + 1 / 2) * midpointNode N n) *
      Real.sin (((k.1 : ℝ) + 1 / 2) * midpointNode N n)) *
      pi_div_N_mul_sqrt_two_div_pi_sq hN

/-- Exactness of the `N`-point midpoint rule on products of Neumann–Dirichlet eigenfunctions
with frequencies `1 ≤ j + 1, k + 1 ≤ N`. -/
theorem midpointRule_basis1D_nd_exact {N : ℕ} (hN : 0 < N) (j k : Fin N) :
    midpointRule N
        (fun x => basis1D .neumannDirichlet (j.1 + 1) x *
          basis1D .neumannDirichlet (k.1 + 1) x) =
      if j = k then 1 else 0 := by
  have hjk := congr_fun (congr_fun (dctIV_mul_transpose N) j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
  rw [← hjk, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [basis1D_nd, basis1D_nd, dctIV_apply, dctIV_apply,
    midpoint_angle_eq hN n, midpoint_angle_eq hN n]
  have h1 : ((j.1 + 1 : ℕ) : ℝ) - 1 / 2 = (j.1 : ℝ) + 1 / 2 := by push_cast; ring
  have h2 : ((k.1 + 1 : ℕ) : ℝ) - 1 / 2 = (k.1 : ℝ) + 1 / 2 := by push_cast; ring
  rw [h1, h2]
  linear_combination
    (Real.cos (((j.1 : ℝ) + 1 / 2) * midpointNode N n) *
      Real.cos (((k.1 : ℝ) + 1 / 2) * midpointNode N n)) *
      pi_div_N_mul_sqrt_two_div_pi_sq hN

private theorem basis1D_nn_eq_dctII_scaled {N : ℕ} (j : Fin N) (x : ℝ) :
    basis1D .neumannNeumann (j.1 + 1) x =
      Real.sqrt (2 / Real.pi) * dctIIWeight N j * Real.cos ((j.1 : ℝ) * x) := by
  by_cases hj : j.1 = 0
  · rw [hj, Nat.zero_add, basis1D_nn_one, dctIIWeight_def,
      ite_eq_left_iff.mpr (fun h => absurd hj h)]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [Real.rpow_neg hpi.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h2]
  · have hj1 : j.1 + 1 ≠ 1 := by omega
    rw [basis1D_nn_of_ne_one hj1, dctIIWeight_def,
      ite_eq_right_iff.mpr (fun h => absurd h hj), mul_one]
    have hsub : ((j.1 + 1 : ℕ) : ℝ) - 1 = (j.1 : ℝ) := by push_cast; ring
    rw [hsub]

/-- Exactness of the `N`-point midpoint rule on products of Neumann–Neumann eigenfunctions
with frequencies `1 ≤ j + 1, k + 1 ≤ N`. -/
theorem midpointRule_basis1D_nn_exact {N : ℕ} (hN : 0 < N) (j k : Fin N) :
    midpointRule N
        (fun x => basis1D .neumannNeumann (j.1 + 1) x *
          basis1D .neumannNeumann (k.1 + 1) x) =
      if j = k then 1 else 0 := by
  have hjk := congr_fun (congr_fun (dctII_mul_transpose N) j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
  rw [← hjk, midpointRule_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [basis1D_nn_eq_dctII_scaled j, basis1D_nn_eq_dctII_scaled k, dctII_apply, dctII_apply,
    midpoint_angle_eq hN n, midpoint_angle_eq hN n]
  linear_combination
    (dctIIWeight N j * dctIIWeight N k *
      Real.cos ((j.1 : ℝ) * midpointNode N n) *
      Real.cos ((k.1 : ℝ) * midpointNode N n)) *
      pi_div_N_mul_sqrt_two_div_pi_sq hN

/-! ### Exact boundary evaluation for Dirichlet–Neumann eigenfunctions -/

/-- Exact evaluation of the Dirichlet–Neumann eigenfunction `φ_k` at `x = π`:
`φ_k(π) = √(2 / π) (-1)^{k + 1}` for every `k ≥ 1`. -/
theorem basis1D_dn_eval_pi (k : ℕ) (hk : 1 ≤ k) :
    basis1D .dirichletNeumann k Real.pi = Real.sqrt (2 / Real.pi) * (-1 : ℝ) ^ (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [basis1D_dn]
  congr 1
  have harg : (((m + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi = Real.pi / 2 + (m : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, pow_succ, pow_succ]
  ring

end Papers.arxiv_2210_14129
