module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon E. Choque-Rivero, Monika Winklmeier,
   "Explicit relation between two resolvent matrices of the truncated Hausdorff matrix moment
   problem", arXiv:2210.00374, https://arxiv.org/abs/2210.00374. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00374.OddMoments
public import Papers.arxiv_2210_00374.PowerSeriesPointAEven

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Taylor Expansion of `U^{(2n)}(z)` at `z = a`

Appendix A of `arXiv:2210.00374`: Taylor expansion of the
odd-moment resolvent matrix `U^{(2n)}(z)` at `z = a`.

## Main declarations

- `Papers.arxiv_2210_00374.conjTranspose_polyQ_three_eval_conj_eq_taylor`,
  `iteratedDeriv_conjTranspose_polyQ_three_eq_zero_of_lt`: Taylor formula and derivative vanishing
  above degree `n` for `Q_{3,n}^*(\bar z)`.
- `Papers.arxiv_2210_00374.conjTranspose_polyQ_four_eval_conj_eq_taylor`,
  `iteratedDeriv_conjTranspose_polyQ_four_eq_zero_of_lt`: Taylor formula and derivative vanishing
  above degree `n` for `Q_{4,n}^*(\bar z)`.
- `Papers.arxiv_2210_00374.coeffDTilde`, `coeffDTilde_zero`, `coeffDTilde_of_one_le`,
  `coeffDTilde_factor_of_one_le`, `coeffDTilde_succ_n`, `coeffDTilde_succ_n_eq`,
  `coeffDTilde_eq_zero_of_gt`, `resolventPointAOdd_eq_sum`, `resolventPointAOdd_eq_sum_of_odd`:
  coefficients `\widetilde D_j` and Taylor expansion
  `U^{(2n)}(z) = ∑_{j=0}^{n+1} (z - a)^j \widetilde D_j`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Introduction (lines 372–379): .
  - Appendix A (lines 2742–2786): .

## Formalization Notes

- None.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_00374

section OddPolyTaylor

variable {q : ℕ}

/-- Power series expansion in `z` of `Q_{3,n}^*(\bar z)`. -/
theorem conjTranspose_polyQ_three_eval_conj_eq_range_sum (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    (polyQ a b s .three n (star z))ᴴ =
      ∑ k ∈ Finset.range (n + 1), z ^ k •
        ((uVec3 b s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .three n) := by
  rw [conjTranspose_polyQ_three, conjTranspose_blockShiftResolvent_conj, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Taylor expansion at `z = x₀` of `Q_{3,n}^*(\bar z)`. -/
theorem conjTranspose_polyQ_three_eval_conj_eq_taylor (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (x₀ z : ℂ) :
    (polyQ a b s .three n (star z))ᴴ =
      ∑ j ∈ Finset.range (n + 1), (z - x₀) ^ j • (((j.factorial : ℂ)⁻¹) •
        iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .three n (star w))ᴴ) x₀) :=
  poly_sum_eq_taylor_sub n x₀
    (fun k ↦ (uVec3 b s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .three n)
    (fun w : ℂ ↦ (polyQ a b s .three n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_three_eval_conj_eq_range_sum a b s n w) z

/-- Higher derivatives (`n < j`) of `Q_{3,n}^*(\bar z)` vanish identically. -/
theorem iteratedDeriv_conjTranspose_polyQ_three_eq_zero_of_lt (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ} (hj : n < j) (x₀ : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .three n (star w))ᴴ) x₀ = 0 :=
  iteratedDeriv_poly_sum_eq_zero_of_lt hj x₀ _
    (fun w : ℂ ↦ (polyQ a b s .three n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_three_eval_conj_eq_range_sum a b s n w)

/-- Power series expansion in `z` of `Q_{4,n}^*(\bar z)`. -/
theorem conjTranspose_polyQ_four_eval_conj_eq_range_sum (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    (polyQ a b s .four n (star z))ᴴ =
      ∑ k ∈ Finset.range (n + 1), z ^ k •
        ((uVec4 a s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .four n) := by
  rw [conjTranspose_polyQ_four, conjTranspose_blockShiftResolvent_conj, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Taylor expansion at `z = x₀` of `Q_{4,n}^*(\bar z)`. -/
theorem conjTranspose_polyQ_four_eval_conj_eq_taylor (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (x₀ z : ℂ) :
    (polyQ a b s .four n (star z))ᴴ =
      ∑ j ∈ Finset.range (n + 1), (z - x₀) ^ j • (((j.factorial : ℂ)⁻¹) •
        iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .four n (star w))ᴴ) x₀) :=
  poly_sum_eq_taylor_sub n x₀
    (fun k ↦ (uVec4 a s n)ᴴ * ((blockShift n q)ᴴ) ^ k * sigmaMat a b s .four n)
    (fun w : ℂ ↦ (polyQ a b s .four n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_four_eval_conj_eq_range_sum a b s n w) z

/-- Higher derivatives (`n < j`) of `Q_{4,n}^*(\bar z)` vanish identically. -/
theorem iteratedDeriv_conjTranspose_polyQ_four_eq_zero_of_lt (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ} (hj : n < j) (x₀ : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (polyQ a b s .four n (star w))ᴴ) x₀ = 0 :=
  iteratedDeriv_poly_sum_eq_zero_of_lt hj x₀ _
    (fun w : ℂ ↦ (polyQ a b s .four n (star w))ᴴ)
    (fun w ↦ conjTranspose_polyQ_four_eval_conj_eq_range_sum a b s n w)

end OddPolyTaylor

section ExpansionPointAOdd

variable {q : ℕ}

private lemma fromBlocks_congr {l m n o α : Type*}
    {A₁ A₂ : Matrix l n α} {B₁ B₂ : Matrix l o α}
    {C₁ C₂ : Matrix m n α} {D₁ D₂ : Matrix m o α}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  subst hA hB hC hD
  rfl

/-- Coefficient matrix `\widetilde D_j` in the Taylor expansion  of `U^{(2n)}(z)`
around `z = a`. -/
noncomputable def coeffDTilde (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n j : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  let q4aInv := ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹
  let p3aInv := ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹
  let invBA : ℂ := (((b - a : ℝ)⁻¹ : ℝ) : ℂ)
  let fQ4 := fun z : ℂ ↦ (polyQ a b s .four n (star z))ᴴ
  let fQ3 := fun z : ℂ ↦ (polyQ a b s .three n (star z))ᴴ
  let fP4 := fun z : ℂ ↦ (polyP a b s .four n (star z))ᴴ
  let fP3 := fun z : ℂ ↦ (polyP a b s .three n (star z))ᴴ
  match j with
  | 0 => Matrix.fromBlocks 1 (invBA • (fQ3 (a : ℂ) * p3aInv)) 0 1
  | j' + 1 =>
    let k := j' + 1
    Matrix.fromBlocks
      (((k.factorial : ℂ)⁻¹) • (iteratedDeriv k fQ4 (a : ℂ) * q4aInv))
      (((k.factorial : ℂ)⁻¹ * invBA) • (iteratedDeriv k fQ3 (a : ℂ) * p3aInv))
      ((((k.factorial : ℂ)⁻¹ * (k : ℂ)) • iteratedDeriv j' fP4 (a : ℂ)) * q4aInv)
      (((k.factorial : ℂ)⁻¹) • ((iteratedDeriv k fP3 (a : ℂ) -
        ((k : ℂ) * invBA) • iteratedDeriv j' fP3 (a : ℂ)) * p3aInv))

/-- Explicit formula for `\widetilde D_0` (, lines 2746–2750). -/
theorem coeffDTilde_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffDTilde a b s n 0 =
      Matrix.fromBlocks 1
        ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
          ((polyQ a b s .three n (a : ℂ))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹))
        0 1 := by
  simp [coeffDTilde]

/-- Explicit block formula for `\widetilde D_j` for all `1 ≤ j` (covering `1 ≤ j ≤ n` in
, lines 2752–2760). -/
theorem coeffDTilde_of_one_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    coeffDTilde a b s n j =
      ((j.factorial : ℂ)⁻¹) •
        Matrix.fromBlocks
          (iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .four n (star z))ᴴ) (a : ℂ) *
            ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)
          ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
            (iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .three n (star z))ᴴ) (a : ℂ) *
              ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹))
          (((j : ℂ) •
              iteratedDeriv (j - 1) (fun z : ℂ ↦ (polyP a b s .four n (star z))ᴴ) (a : ℂ)) *
            ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)
          ((iteratedDeriv j (fun z : ℂ ↦ (polyP a b s .three n (star z))ᴴ) (a : ℂ) -
              ((j : ℂ) * (((b - a : ℝ)⁻¹ : ℝ) : ℂ)) •
                iteratedDeriv (j - 1) (fun z : ℂ ↦ (polyP a b s .three n (star z))ᴴ) (a : ℂ)) *
            ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [coeffDTilde, Nat.add_sub_cancel, Matrix.fromBlocks_smul, smul_smul, Matrix.smul_mul]

/-- Factored `2 × 2` block product form of `\widetilde D_j` for `1 ≤ j` (,
lines 2762–2774). -/
theorem coeffDTilde_factor_of_one_le {a b : ℝ} (hab : a ≠ b)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    coeffDTilde a b s n j =
      ((j.factorial : ℂ)⁻¹) •
        (Matrix.fromBlocks
          (iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .four n (star z))ᴴ) (a : ℂ))
          (iteratedDeriv j (fun z : ℂ ↦ (polyQ a b s .three n (star z))ᴴ) (a : ℂ))
          ((j : ℂ) •
            iteratedDeriv (j - 1) (fun z : ℂ ↦ (polyP a b s .four n (star z))ᴴ) (a : ℂ))
          (((b - a : ℝ) : ℂ) •
              iteratedDeriv j (fun z : ℂ ↦ (polyP a b s .three n (star z))ᴴ) (a : ℂ) -
            (j : ℂ) •
              iteratedDeriv (j - 1) (fun z : ℂ ↦ (polyP a b s .three n (star z))ᴴ) (a : ℂ)) *
        Matrix.fromBlocks (((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹) 0 0
          ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) • ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) := by
  have hba : ((b - a : ℝ) : ℂ) * (((b - a : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm), Complex.ofReal_one]
  rw [coeffDTilde_of_one_le a b s n hj, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul]
  congr 1
  refine fromBlocks_congr rfl rfl rfl ?_
  simp only [Matrix.sub_mul, Matrix.smul_mul, smul_sub, smul_smul]
  rw [mul_comm _ ((b - a : ℝ) : ℂ), hba, one_smul, mul_comm _ (j : ℂ)]

/-- Explicit formula for `\widetilde D_{n+1}` (, lines 2776–2782). -/
theorem coeffDTilde_succ_n (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffDTilde a b s n (n + 1) =
      ((n.factorial : ℂ)⁻¹) •
        Matrix.fromBlocks 0 0
          (iteratedDeriv n (fun z : ℂ ↦ (polyP a b s .four n (star z))ᴴ) (a : ℂ) *
            ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)
          (-((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
            (iteratedDeriv n (fun z : ℂ ↦ (polyP a b s .three n (star z))ᴴ) (a : ℂ) *
              ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹))) := by
  rw [coeffDTilde_of_one_le a b s n (by omega)]
  have hQ4 := iteratedDeriv_conjTranspose_polyQ_four_eq_zero_of_lt a b s (n := n) (j := n + 1)
    (Nat.lt_succ_self n) (a : ℂ)
  have hQ3 := iteratedDeriv_conjTranspose_polyQ_three_eq_zero_of_lt a b s (n := n) (j := n + 1)
    (Nat.lt_succ_self n) (a : ℂ)
  have hP3 := iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .three (n := n) (j := n + 1)
    (Nat.lt_succ_self n) (a : ℂ)
  have hfac : (((n + 1).factorial : ℂ)⁻¹ * ((n : ℂ) + 1)) = (n.factorial : ℂ)⁻¹ := by
    have hf : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by positivity
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hf]
    field_simp [hn1, hn0]
  simp only [Nat.add_sub_cancel, hQ4, hQ3, hP3, Matrix.zero_mul, smul_zero, zero_sub,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.fromBlocks_smul, smul_neg, smul_smul]
  refine fromBlocks_congr rfl rfl ?_ ?_
  · push_cast
    rw [hfac]
  · push_cast
    rw [← mul_assoc, hfac]

/-- Simplified value of `\widetilde D_{n+1}` using `P_{r,n}^{*[n]}(a) = n! I_q`:
`\widetilde D_{n+1} = [[0, 0], [Q_{4,n}^{*-1}(a), -(b - a)⁻¹ P_{3,n}^{*-1}(a)]]`. -/
theorem coeffDTilde_succ_n_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffDTilde a b s n (n + 1) =
      Matrix.fromBlocks 0 0
        (((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)
        (-((((b - a : ℝ)⁻¹ : ℝ) : ℂ) • ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) := by
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeffDTilde_succ_n, iteratedDeriv_conjTranspose_polyP_top,
    iteratedDeriv_conjTranspose_polyP_top, Matrix.fromBlocks_smul, smul_zero, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_neg, smul_smul, smul_smul]
  refine fromBlocks_congr rfl rfl ?_ ?_
  · rw [inv_mul_cancel₀ hnf, one_smul]
  · rw [smul_smul, mul_comm (n.factorial : ℂ)⁻¹ _, mul_assoc, inv_mul_cancel₀ hnf, mul_one]

/-- Higher Taylor coefficients vanish: `\widetilde D_j = 0` for `n + 1 < j`. -/
theorem coeffDTilde_eq_zero_of_gt (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ}
    (hj : n + 1 < j) : coeffDTilde a b s n j = 0 := by
  rw [coeffDTilde_of_one_le a b s n (by omega),
    iteratedDeriv_conjTranspose_polyQ_four_eq_zero_of_lt a b s (by omega),
    iteratedDeriv_conjTranspose_polyQ_three_eq_zero_of_lt a b s (by omega),
    iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .four (by omega),
    iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .three (by omega),
    iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .three (by omega)]
  simp [Matrix.fromBlocks_zero]

private lemma resDeltaOdd_eq_sum_sub {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (hP3 : IsUnit (polyP a b s .three n (a : ℂ))) (z : ℂ) :
    resDeltaOdd a b s n z =
      ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₂₂ := by
  have hP3hdet : IsUnit (polyP a b s .three n (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hP3).star
  let invBA : ℂ := (((b - a : ℝ)⁻¹ : ℝ) : ℂ)
  have hba : invBA * ((b : ℂ) - z) = 1 - invBA * (z - (a : ℂ)) := by
    have h1 : invBA * ((b - a : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), Complex.ofReal_one]
    have h2 : ((b : ℂ) - z) = ((b - a : ℝ) : ℂ) - (z - (a : ℂ)) := by push_cast; ring
    rw [h2, mul_sub, h1]
  let p : ℕ → Matrix (Fin q) (Fin q) ℂ := fun k ↦
    ((k.factorial : ℂ)⁻¹) •
      (iteratedDeriv k (fun w : ℂ ↦ (polyP a b s .three n (star w))ᴴ) (a : ℂ) *
        ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)
  have hp0 : p 0 = 1 := by
    simp [p, iteratedDeriv_zero, RCLike.star_def, Complex.conj_ofReal,
      Matrix.mul_nonsing_inv _ hP3hdet]
  have hP3_sum :
      (polyP a b s .three n (star z))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ =
        ∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ k • p k := by
    rw [conjTranspose_polyP_eval_conj_eq_taylor a b s .three n (a : ℂ) z, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [p]
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ k • p k =
        1 + ∑ k ∈ Finset.range n, (z - (a : ℂ)) ^ (k + 1) • p (k + 1) := by
    rw [Finset.sum_range_succ' (n := n), pow_zero, one_smul, hp0, add_comm]
  have hsum2 :
      (-invBA * (z - (a : ℂ))) •
          (∑ k ∈ Finset.range (n + 1), (z - (a : ℂ)) ^ k • p k) =
        (∑ k ∈ Finset.range n, (z - (a : ℂ)) ^ (k + 1) • (-invBA • p k)) +
          (z - (a : ℂ)) ^ (n + 1) • (-invBA • p n) := by
    rw [Finset.smul_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul _ _ (p k), smul_smul _ _ (p k), pow_succ']
      congr 1
      ring
    · rw [smul_smul _ _ (p n), smul_smul _ _ (p n), pow_succ']
      congr 1
      ring
  have hRHS :
      ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₂₂ =
        1 + (∑ k ∈ Finset.range n,
            (z - (a : ℂ)) ^ (k + 1) • (p (k + 1) - invBA • p k)) +
          (z - (a : ℂ)) ^ (n + 1) • (-invBA • p n) := by
    rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ (n := n)]
    simp only [pow_zero, one_smul, coeffDTilde, Matrix.toBlocks_fromBlocks₂₂]
    have htop :
        ((n + 1).factorial : ℂ)⁻¹ •
            ((iteratedDeriv (n + 1) (fun w : ℂ ↦ (polyP a b s .three n (star w))ᴴ) (a : ℂ) -
                (((n + 1 : ℕ) : ℂ) * invBA) •
                  iteratedDeriv n (fun w : ℂ ↦ (polyP a b s .three n (star w))ᴴ) (a : ℂ)) *
              ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) =
          -invBA • p n := by
      rw [iteratedDeriv_conjTranspose_polyP_eq_zero_of_lt a b s .three (Nat.lt_succ_self n),
        zero_sub, Matrix.neg_mul, smul_neg, Matrix.smul_mul, smul_smul]
      have hfac : (((n + 1).factorial : ℂ)⁻¹ * ((n : ℂ) + 1)) = (n.factorial : ℂ)⁻¹ := by
        have hf : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hn1 : ((n : ℂ) + 1) ≠ 0 := by positivity
        have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [hf]
        field_simp [hn1, hn0]
      simp only [p, smul_smul, invBA]
      rw [← neg_smul]
      congr 1
      rw [← mul_assoc]
      push_cast
      rw [hfac, mul_comm, neg_mul]
    rw [htop]
    have hmid :
        ∑ x ∈ Finset.range n, (z - (a : ℂ)) ^ (x + 1) •
            (((x + 1).factorial : ℂ)⁻¹ •
              ((iteratedDeriv (x + 1) (fun w : ℂ ↦ (polyP a b s .three n (star w))ᴴ) (a : ℂ) -
                  (((x + 1 : ℕ) : ℂ) * invBA) •
                    iteratedDeriv x (fun w : ℂ ↦ (polyP a b s .three n (star w))ᴴ) (a : ℂ)) *
                ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) =
          ∑ k ∈ Finset.range n, (z - (a : ℂ)) ^ (k + 1) • (p (k + 1) - invBA • p k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hfac : (((k + 1).factorial : ℂ)⁻¹ * ((k : ℂ) + 1)) = (k.factorial : ℂ)⁻¹ := by
        have hf : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hk1 : ((k : ℂ) + 1) ≠ 0 := by positivity
        have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hf]
        field_simp [hk1, hk0]
      simp only [p, Matrix.sub_mul, Matrix.smul_mul, smul_sub, smul_smul, invBA]
      congr 2
      rw [← mul_assoc]
      push_cast
      rw [hfac, mul_comm]
    rw [hmid]
    abel
  rw [resDeltaOdd_def, smul_smul, show (((b - a : ℝ)⁻¹ : ℝ) : ℂ) * ((b : ℂ) - z) =
      1 - invBA * (z - (a : ℂ)) from hba, hP3_sum, sub_eq_add_neg, add_smul, one_smul]
  nth_rw 1 [hsum1]
  rw [← neg_mul, hsum2, hRHS, add_assoc 1, ← add_assoc (∑ _ ∈ _, _), ← Finset.sum_add_distrib,
    ← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add, neg_smul, ← sub_eq_add_neg]

/-- Taylor series expansion  of `U^{(2n)}(z)` around `z = a`:
`U^{(2n)}(z) = ∑_{j=0}^{n+1} (z - a)^j \widetilde D_j`. -/
theorem resolventPointAOdd_eq_sum {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (hQ4 : IsUnit (polyQ a b s .four n (a : ℂ)))
    (hP3 : IsUnit (polyP a b s .three n (a : ℂ))) (z : ℂ) :
    resolventPointAOdd a b s n z =
      ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • coeffDTilde a b s n j := by
  have hQ4hdet : IsUnit (polyQ a b s .four n (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hQ4).star
  have hDtop := coeffDTilde_succ_n_eq a b s n
  have h11 :
      resAlphaOdd a b s n z =
        ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₁₁ := by
    rw [resAlphaOdd_def, conjTranspose_polyQ_four_eval_conj_eq_taylor a b s n (a : ℂ) z,
      Matrix.sum_mul, Finset.sum_range_succ
        (fun j ↦ (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₁₁) (n + 1),
      hDtop, Matrix.toBlocks_fromBlocks₁₁, smul_zero, add_zero]
    rw [Finset.sum_range_succ' (n := n), Finset.sum_range_succ' (n := n)]
    simp only [pow_zero, one_smul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      RCLike.star_def, Complex.conj_ofReal, Matrix.mul_nonsing_inv _ hQ4hdet, coeffDTilde,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.smul_mul]
  have h12 :
      resBetaOdd a b s n z =
        ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₁₂ := by
    rw [resBetaOdd_def, conjTranspose_polyQ_three_eval_conj_eq_taylor a b s n (a : ℂ) z,
      Matrix.sum_mul, Finset.smul_sum, Finset.sum_range_succ
        (fun j ↦ (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₁₂) (n + 1),
      hDtop, Matrix.toBlocks_fromBlocks₁₂, smul_zero, add_zero]
    rw [Finset.sum_range_succ' (n := n), Finset.sum_range_succ' (n := n)]
    simp only [pow_zero, one_smul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      RCLike.star_def, Complex.conj_ofReal, coeffDTilde, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.smul_mul, smul_smul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  have h21 :
      resGammaOdd a b s n z =
        ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • (coeffDTilde a b s n j).toBlocks₂₁ := by
    rw [resGammaOdd_def, conjTranspose_polyP_eval_conj_eq_taylor a b s .four n (a : ℂ) z,
      Matrix.sum_mul, Finset.smul_sum, Finset.sum_range_succ' (n := n + 1)]
    simp only [pow_zero, coeffDTilde, Matrix.toBlocks_fromBlocks₂₁, smul_zero, add_zero]
    rw [add_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.smul_mul, smul_smul, pow_succ']
    congr 1
    have hfac : (((k + 1).factorial : ℂ)⁻¹ * ((k : ℂ) + 1)) = (k.factorial : ℂ)⁻¹ := by
      have hf : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by positivity
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hf]
      field_simp [hk1, hk0]
    push_cast
    rw [hfac]
    ring
  have h22 := resDeltaOdd_eq_sum_sub hab s n hP3 z
  rw [resolventPointAOdd_def]
  ext (i | i) (j | j)
  · have h := congrFun (congrFun h11 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₁] using h
  · have h := congrFun (congrFun h12 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₂] using h
  · have h := congrFun (congrFun h21 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₁] using h
  · have h := congrFun (congrFun h22 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₂] using h

/-- Taylor series expansion  of `U^{(2n)}(z)` around `z = a` under
`IsHausdorffPosDefOdd`. -/
theorem resolventPointAOdd_eq_sum_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (z : ℂ) :
    resolventPointAOdd a b s n z =
      ∑ j ∈ Finset.range (n + 2), (z - (a : ℂ)) ^ j • coeffDTilde a b s n j :=
  resolventPointAOdd_eq_sum hab.ne s n
    (isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd)
    (isUnit_polyP_three_at_a_of_odd hab hs le_rfl hOdd) z

end ExpansionPointAOdd

end Papers.arxiv_2210_00374
