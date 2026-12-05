module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.PfaffianDysonMehta

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Dyson–Mehta Integration Recurrences and Kernel Factorizations

This module formalizes under standard Lean axioms the exact algebraic determinantal and Pfaffian
factorizations of the rotationally invariant complex ($\beta = 2$) and symplectic ($\beta = 4$)
Coulomb gas Gibbs weights, together with the one-variable Dyson–Mehta integration recurrence for the
determinantal ($\beta = 2$) kernel (re-exporting the $\beta = 4$ Pfaffian recurrence from
`PfaffianDysonMehta`):

- Exact $k = N$ algebraic factorizations `det_planarKernel_eq_complexGibbsWeight` and
  `pfaffian_symplecticKernelMatrix_eq_symplecticGibbsWeight`;
- Dyson–Mehta one-variable integration identity `integral_det_planarKernel_snoc` ($\beta = 2$).

## Main declarations

- `Papers.arxiv_2206_08815.det_planarKernel_eq_complexGibbsWeight`,
  `Papers.arxiv_2206_08815.pfaffian_symplecticKernelMatrix_eq_symplecticGibbsWeight`
- `Papers.arxiv_2206_08815.integral_det_planarKernel_snoc`

## Source correspondence

- `ABEv2.tex`, Section 2 (`\label{Var-finite-N}`, `\eqref{RNk det}`,
  `\eqref{RNk Pfa}`, lines 870–1060).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### 1. Exact $k = N$ algebraic factorizations ($\beta = 2$ and $\beta = 4$) -/

/-- Algebraic $k = N$ determinantal factorization of the planar complex ($\beta = 2$) kernel matrix
into the normalized Gibbs weight. -/
theorem det_planarKernel_eq_complexGibbsWeight (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) :
    (Matrix.of fun i j : Fin N ↦ planarKernel N g (z i) (z j)).det =
      (((∏ m ∈ Finset.range N, (planarMoment N g m)⁻¹) * complexGibbsWeight N g z : ℝ) : ℂ) := by
  let A : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i m ↦ (halfBoltzmannWeight N g (z i) : ℂ) * (z i) ^ m.1
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun m : Fin N ↦ ((planarMoment N g m.1)⁻¹ : ℂ)
  have hfac : (Matrix.of fun i j : Fin N ↦ planarKernel N g (z i) (z j)) = A * D * Aᴴ := by
    ext i j
    rw [Matrix.of_apply, planarKernel_def, Matrix.mul_apply]
    have hterm (m : Fin N) :
        (A * D) i m * Aᴴ m j =
          ((halfBoltzmannWeight N g (z i) * halfBoltzmannWeight N g (z j) : ℝ) : ℂ) *
            ((z i * starRingEnd ℂ (z j)) ^ m.1 / (planarMoment N g m.1 : ℂ)) := by
      simp only [A, D, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_mul, Complex.star_def, Complex.conj_ofReal, map_pow, mul_pow]
      push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      ((halfBoltzmannWeight N g (z i) * halfBoltzmannWeight N g (z j) : ℝ) : ℂ) *
        ((z i * starRingEnd ℂ (z j)) ^ m / (planarMoment N g m : ℂ))), ← Finset.mul_sum]
  have hdetA : A.det = (∏ i : Fin N, (halfBoltzmannWeight N g (z i) : ℂ)) *
      (Matrix.vandermonde z).det := by
    have hAeq : A = Matrix.of fun i m : Fin N ↦
        (halfBoltzmannWeight N g (z i) : ℂ) * Matrix.vandermonde z i m := by
      ext i m; simp [A, Matrix.vandermonde_apply]
    rw [hAeq, Matrix.det_mul_column]
  have hdet_mul : (A * D * Aᴴ).det = D.det * (A.det * starRingEnd ℂ A.det) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def]; ring
  rw [hfac, hdet_mul, Matrix.det_diagonal, hdetA, map_mul, map_prod]
  have hhalf : (∏ i : Fin N, (halfBoltzmannWeight N g (z i) : ℂ)) *
      (∏ i : Fin N, starRingEnd ℂ (halfBoltzmannWeight N g (z i) : ℂ)) =
      ∏ i : Fin N, (boltzmannWeight N g (z i) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, mul_self_halfBoltzmannWeight]
  have hD : (∏ m : Fin N, ((planarMoment N g m.1)⁻¹ : ℂ)) =
      ((∏ m ∈ Finset.range N, (planarMoment N g m)⁻¹ : ℝ) : ℂ) := by
    rw [Fin.prod_univ_eq_prod_range (fun m ↦ ((planarMoment N g m)⁻¹ : ℂ))]
    push_cast; rfl
  have hrearr : (∏ m : Fin N, ((planarMoment N g m.1)⁻¹ : ℂ)) *
      ((∏ i : Fin N, (halfBoltzmannWeight N g (z i) : ℂ)) * (Matrix.vandermonde z).det *
        ((∏ i : Fin N, starRingEnd ℂ (halfBoltzmannWeight N g (z i) : ℂ)) *
          starRingEnd ℂ (Matrix.vandermonde z).det)) =
      (∏ m : Fin N, ((planarMoment N g m.1)⁻¹ : ℂ)) *
        ((Matrix.vandermonde z).det * starRingEnd ℂ (Matrix.vandermonde z).det) *
        ((∏ i : Fin N, (halfBoltzmannWeight N g (z i) : ℂ)) *
          (∏ i : Fin N, starRingEnd ℂ (halfBoltzmannWeight N g (z i) : ℂ))) := by ring
  rw [hrearr, Complex.mul_conj', hD, hhalf, complexGibbsWeight_def,
    prod_norm_sub_sq_eq_norm_det_vandermonde_sq]
  push_cast; ring

private def swapPairPerm (N : ℕ) : Equiv.Perm (Fin (2 * N)) where
  toFun r := if h : r.1 % 2 = 0 then ⟨r.1 + 1, by have := r.isLt; omega⟩
             else ⟨r.1 - 1, by have := r.isLt; omega⟩
  invFun r := if h : r.1 % 2 = 0 then ⟨r.1 + 1, by have := r.isLt; omega⟩
              else ⟨r.1 - 1, by have := r.isLt; omega⟩
  left_inv r := by
    have hr := r.isLt; dsimp only
    by_cases h1 : r.1 % 2 = 0
    · simp only [h1, ↓reduceDIte, show ¬ ((r.1 + 1) % 2 = 0) by omega]
      apply Fin.ext; dsimp only; omega
    · simp only [h1, ↓reduceDIte, show (r.1 - 1) % 2 = 0 by omega]
      apply Fin.ext; dsimp only; omega
  right_inv r := by
    have hr := r.isLt; dsimp only
    by_cases h1 : r.1 % 2 = 0
    · simp only [h1, ↓reduceDIte, show ¬ ((r.1 + 1) % 2 = 0) by omega]
      apply Fin.ext; dsimp only; omega
    · simp only [h1, ↓reduceDIte, show (r.1 - 1) % 2 = 0 by omega]
      apply Fin.ext; dsimp only; omega

private lemma sign_swapPairPerm (N : ℕ) :
    (Equiv.Perm.sign (swapPairPerm N) : ℂ) = (-1 : ℂ) ^ N := by
  induction N with
  | zero =>
    have h1 : swapPairPerm 0 = 1 := Equiv.ext fun i ↦ Fin.elim0 i
    simp [h1]
  | succ n ih =>
    let emb : Fin (2 * n) ↪ Fin (2 * (n + 1)) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let a : Fin (2 * (n + 1)) := ⟨2 * n, by omega⟩
    let b : Fin (2 * (n + 1)) := ⟨2 * n + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hdecomp : swapPairPerm (n + 1) =
        (swapPairPerm n).viaFintypeEmbedding emb * Equiv.swap a b := by
      ext r
      have hr := r.isLt
      by_cases hlt : r.1 < 2 * n
      · have hra : r ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega
        have hrb : r ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hra hrb,
          show r = emb ⟨r.1, hlt⟩ from Fin.ext rfl, Equiv.Perm.viaFintypeEmbedding_apply_image]
        change (swapPairPerm (n + 1) (emb ⟨r.1, hlt⟩)).1 = (emb (swapPairPerm n ⟨r.1, hlt⟩)).1
        have hemb (x : Fin (2 * n)) : (emb x).1 = x.1 := rfl
        rw [hemb]
        have hswap_val (M : ℕ) (x : Fin (2 * M)) :
            (swapPairPerm M x).1 = if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1 := by
          dsimp only [swapPairPerm, Equiv.coe_fn_mk]; split_ifs <;> rfl
        rw [hswap_val, hswap_val, hemb]
      · have hnot : ∀ x : Fin (2 * (n + 1)), ¬ x.1 < 2 * n → x ∉ Set.range emb := by
          intro x hx ⟨i, hi⟩
          have hv : i.1 = x.1 := congrArg Fin.val hi
          have := i.isLt; omega
        rcases (show r.1 = 2 * n ∨ r.1 = 2 * n + 1 by omega) with h0 | h1
        · have hra : r = a := Fin.ext h0
          rw [hra, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (hnot b (by dsimp [b]; omega))]
          simp [swapPairPerm, a, b]
        · have hrb : r = b := Fin.ext h1
          rw [hrb, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (hnot a (by dsimp [a]; omega))]
          simp only [swapPairPerm, Equiv.coe_fn_mk, b, a,
            show ¬ ((2 * n + 1) % 2 = 0) by omega, ↓reduceDIte]
          omega
    rw [hdecomp, map_mul, Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_swap hab,
      Units.val_mul, Int.cast_mul, ih, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      pow_succ]

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] {N : ℕ} (f : Fin (2 * N) → M) :
    (∑ r : Fin (2 * N), f r) =
      ∑ j : Fin N, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let e : Fin (2 * n + 1 + 1) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
    have hprev : (∑ i : Fin (2 * n), f (e (Fin.castSucc (Fin.castSucc i)))) =
        ∑ j : Fin n,
          (f ⟨2 * (Fin.castSucc j).1, by omega⟩ + f ⟨2 * (Fin.castSucc j).1 + 1, by omega⟩) :=
      ih (fun i ↦ f ⟨i.1, by omega⟩)
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hprev, add_assoc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rfl

private theorem prod_fin_two_mul' {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin (2 * N) → M) :
    (∏ r : Fin (2 * N), f r) =
      ∏ j : Fin N, f ⟨2 * j.1, by omega⟩ * f ⟨2 * j.1 + 1, by omega⟩ := by
  induction N with
  | zero => simp
  | succ n ih =>
    let e : Fin (2 * n + 1 + 1) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
    have hprev : (∏ i : Fin (2 * n), f (e (Fin.castSucc (Fin.castSucc i)))) =
        ∏ j : Fin n,
          f ⟨2 * (Fin.castSucc j).1, by omega⟩ * f ⟨2 * (Fin.castSucc j).1 + 1, by omega⟩ :=
      ih (fun i ↦ f ⟨i.1, by omega⟩)
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hprev, mul_assoc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

/-- Algebraic $k = N$ Pfaffian factorization of the planar symplectic ($\beta = 4$) kernel matrix
into the normalized Gibbs weight. -/
theorem pfaffian_symplecticKernelMatrix_eq_symplecticGibbsWeight (N : ℕ) (g : ℝ → EReal)
    (z : Fin N → ℂ) :
    (∏ j : Fin N, (starRingEnd ℂ (z j) - z j)) *
        (isAlternating_symplecticKernelMatrix N g z).pfaffian =
      (((∏ m ∈ Finset.range N, (skewNorm N g m)⁻¹) * symplecticGibbsWeight N g z : ℝ) : ℂ) := by
  let ζ := symplecticPairTuple z
  let P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := Matrix.of fun m r ↦
    (halfBoltzmannWeight N g (ζ r) : ℂ) *
      if m.1 % 2 = 0 then skewPoly N g (m.1 + 1) (ζ r) / (skewNorm N g (m.1 / 2) : ℂ)
      else skewPoly N g (m.1 - 1) (ζ r)
  have hcongr : Pᵀ * Matrix.symplecticBlockDiag N ℂ * P = symplecticKernelMatrix N g z := by
    ext r s
    simp only [Matrix.mul_apply, transpose_apply, symplecticKernelMatrix_apply]
    rw [sum_fin_two_mul]
    have hterm (k : Fin N) :
        (∑ x : Fin (2 * N), P x r * Matrix.symplecticBlockDiag N ℂ x ⟨2 * k.1, by omega⟩) *
            P ⟨2 * k.1, by omega⟩ s +
          (∑ x : Fin (2 * N), P x r * Matrix.symplecticBlockDiag N ℂ x ⟨2 * k.1 + 1, by omega⟩) *
            P ⟨2 * k.1 + 1, by omega⟩ s =
        ((halfBoltzmannWeight N g (ζ r) * halfBoltzmannWeight N g (ζ s) : ℝ) : ℂ) *
          (skewPoly N g (2 * k.1 + 1) (ζ r) * skewPoly N g (2 * k.1) (ζ s) /
              (skewNorm N g k.1 : ℂ) -
            skewPoly N g (2 * k.1 + 1) (ζ s) * skewPoly N g (2 * k.1) (ζ r) /
              (skewNorm N g k.1 : ℂ)) := by
      have hs1 : ∑ x : Fin (2 * N),
            P x r * Matrix.symplecticBlockDiag N ℂ x ⟨2 * k.1, by omega⟩ =
          -P ⟨2 * k.1 + 1, by omega⟩ r := by
        rw [Finset.sum_eq_single ⟨2 * k.1 + 1, by omega⟩]
        · have hd1 : (2 * k.1 + 1) / 2 = k.1 := by omega
          have hd0 : (2 * k.1) / 2 = k.1 := by omega
          simp [Matrix.symplecticBlockDiag_apply, hd1, hd0]
        · intro x _ hx
          have hne : x.1 ≠ 2 * k.1 + 1 := fun h ↦ hx (Fin.ext h)
          have hz : Matrix.symplecticBlockDiag N ℂ x ⟨2 * k.1, by omega⟩ = 0 := by
            simp only [Matrix.symplecticBlockDiag_apply]
            split_ifs <;> first | rfl | omega
          rw [hz, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ x : Fin (2 * N),
            P x r * Matrix.symplecticBlockDiag N ℂ x ⟨2 * k.1 + 1, by omega⟩ =
          P ⟨2 * k.1, by omega⟩ r := by
        rw [Finset.sum_eq_single ⟨2 * k.1, by omega⟩]
        · have hd1 : (2 * k.1 + 1) / 2 = k.1 := by omega
          have hd0 : (2 * k.1) / 2 = k.1 := by omega
          simp [Matrix.symplecticBlockDiag_apply, hd1, hd0]
        · intro x _ hx
          have hne : x.1 ≠ 2 * k.1 := fun h ↦ hx (Fin.ext h)
          have hz : Matrix.symplecticBlockDiag N ℂ x ⟨2 * k.1 + 1, by omega⟩ = 0 := by
            simp only [Matrix.symplecticBlockDiag_apply]
            split_ifs <;> first | rfl | omega
          rw [hz, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hd0 : (2 * k.1) / 2 = k.1 := by omega
      have hsub1 : (2 * k.1 + 1) - 1 = 2 * k.1 := by omega
      rw [hs1, hs2]
      simp only [P, Matrix.of_apply, Nat.mul_mod_right, ↓reduceIte, hd0, hsub1,
        show (2 * k.1 + 1) % 2 ≠ 0 by omega]
      push_cast; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, skewPreKernel_def, skewPreKernelG_def, skewPreKernelG_def,
      ← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k ↦
        skewPoly N g (2 * k + 1) (ζ r) * skewPoly N g (2 * k) (ζ s) / (skewNorm N g k : ℂ) -
          skewPoly N g (2 * k + 1) (ζ s) * skewPoly N g (2 * k) (ζ r) / (skewNorm N g k : ℂ))]
  have hpf : (isAlternating_symplecticKernelMatrix N g z).pfaffian = P.det := by
    have h1 := (Matrix.isAlternating_symplecticBlockDiag N ℂ).pfaffian_congr P
    rw [Matrix.IsAlternating.pfaffian_eq_of_eq _ (isAlternating_symplecticKernelMatrix N g z) rfl
        (fun i j ↦ congrFun (congrFun hcongr i) j),
      Matrix.pfaffian_symplecticBlockDiag, mul_one] at h1
    exact h1
  let c : Fin (2 * N) → ℂ := fun m ↦ if m.1 % 2 = 0 then (skewNorm N g (m.1 / 2) : ℂ)⁻¹ else 1
  let Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.of fun r m ↦ skewPoly N g m.1 (ζ r)
  let Rmat : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := Qᵀ.submatrix (swapPairPerm N) id
  have hP_eq : P = Matrix.of fun m r ↦
      c m * (Matrix.of fun m' r' ↦ (halfBoltzmannWeight N g (ζ r') : ℂ) * Rmat m' r') m r := by
    ext m r
    have hR : Rmat m r = skewPoly N g (swapPairPerm N m).1 (ζ r) := rfl
    have hsw : (swapPairPerm N m).1 = if m.1 % 2 = 0 then m.1 + 1 else m.1 - 1 := by
      dsimp only [swapPairPerm, Equiv.coe_fn_mk]; split_ifs <;> rfl
    simp only [P, c, Matrix.of_apply, hR, hsw]
    by_cases hmod : m.1 % 2 = 0
    · simp only [hmod, ↓reduceIte]; ring
    · simp only [hmod, ↓reduceIte]; ring
  have hP_det : P.det = (-1 : ℂ) ^ N *
      (∏ k ∈ Finset.range N, ((skewNorm N g k)⁻¹ : ℂ)) *
      (∏ j : Fin N, (boltzmannWeight N g (z j) : ℂ)) *
      (Matrix.vandermonde ζ).det := by
    rw [hP_eq, Matrix.det_mul_column, Matrix.det_mul_row,
      show Rmat.det = (Equiv.Perm.sign (swapPairPerm N) : ℂ) * Qᵀ.det from
        Matrix.det_permute (swapPairPerm N) Qᵀ,
      Matrix.det_transpose, sign_swapPairPerm,
      show Q.det = (Matrix.vandermonde ζ).det from det_skewPoly_eq_vandermonde N g ζ]
    have hc_prod : (∏ m : Fin (2 * N), c m) =
        ∏ k ∈ Finset.range N, ((skewNorm N g k)⁻¹ : ℂ) := by
      rw [prod_fin_two_mul']
      have hterm : ∀ j : Fin N, c ⟨2 * j.1, by omega⟩ * c ⟨2 * j.1 + 1, by omega⟩ =
          ((skewNorm N g j.1)⁻¹ : ℂ) := fun j ↦ by
        have hd0 : (2 * j.1) / 2 = j.1 := by omega
        simp [c, hd0]
      simp_rw [hterm]
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ ((skewNorm N g k)⁻¹ : ℂ))]
    have hw_prod : (∏ r : Fin (2 * N), (halfBoltzmannWeight N g (ζ r) : ℂ)) =
        ∏ j : Fin N, (boltzmannWeight N g (z j) : ℂ) := by
      rw [prod_fin_two_mul']
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [ζ, symplecticPairTuple_two_mul, symplecticPairTuple_two_mul_add_one,
        halfBoltzmannWeight_conj]
      rw [← Complex.ofReal_mul, mul_self_halfBoltzmannWeight]
    rw [hc_prod, hw_prod]; ring
  have hsign_prod : (∏ j : Fin N, (starRingEnd ℂ (z j) - z j)) =
      (-1 : ℂ) ^ N * ∏ j : Fin N, (z j - starRingEnd ℂ (z j)) := by
    have h1 : ∀ j : Fin N, starRingEnd ℂ (z j) - z j = (-1 : ℂ) * (z j - starRingEnd ℂ (z j)) :=
      fun j ↦ by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hneg_sq : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  rw [hpf, hP_det, hsign_prod]
  have hstep :
      (-1 : ℂ) ^ N * (∏ j : Fin N, (z j - starRingEnd ℂ (z j))) *
          ((-1 : ℂ) ^ N * (∏ k ∈ Finset.range N, ((skewNorm N g k)⁻¹ : ℂ)) *
            (∏ j : Fin N, (boltzmannWeight N g (z j) : ℂ)) * (Matrix.vandermonde ζ).det) =
      ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * (∏ k ∈ Finset.range N, ((skewNorm N g k)⁻¹ : ℂ)) *
        ((∏ j : Fin N, (z j - starRingEnd ℂ (z j))) * (Matrix.vandermonde ζ).det) *
        (∏ j : Fin N, (boltzmannWeight N g (z j) : ℂ)) := by ring
  rw [hstep, hneg_sq, one_mul, prod_sub_conj_mul_det_vandermonde_symplecticPairTuple,
    symplecticGibbsWeight_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_pow,
    Finset.prod_mul_distrib]
  ring

/-! ### 2. Dyson–Mehta one-variable integration theorems ($\beta = 2$ and $\beta = 4$) -/

private theorem integrable_planarKernel_prod {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (u v : ℂ) :
    Integrable (fun w : ℂ ↦ planarKernel N g u w * planarKernel N g w v) planarAreaMeasure := by
  have hfun (w : ℂ) : planarKernel N g u w * planarKernel N g w v =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          (u ^ j / (planarMoment N g j : ℂ)) *
          ((starRingEnd ℂ v) ^ k / (planarMoment N g k : ℂ))) *
        (w ^ k * (starRingEnd ℂ w) ^ j * (boltzmannWeight N g w : ℂ)) := by
    have hprod :
        (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
          ((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ)) =
        ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          (boltzmannWeight N g w : ℂ) := by
      rw [← mul_self_halfBoltzmannWeight N g w]; push_cast; ring
    simp only [planarKernel_def]
    calc
      (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N, (u * starRingEnd ℂ w) ^ j / (planarMoment N g j : ℂ)) *
        (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N, (w * starRingEnd ℂ v) ^ k / (planarMoment N g k : ℂ))
        = (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
            ((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ)) *
            ((∑ j ∈ Finset.range N, (u * starRingEnd ℂ w) ^ j / (planarMoment N g j : ℂ)) *
              ∑ k ∈ Finset.range N, (w * starRingEnd ℂ v) ^ k / (planarMoment N g k : ℂ)) := by ring
      _ = _ := by
        rw [hprod, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, mul_pow]; ring
  simp_rw [hfun]
  refine integrable_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ ?_
  have := Finset.mem_range.mp hj; have := Finset.mem_range.mp hk
  exact (h.integrable_pow_mul_conj_pow (by omega)).const_mul _

private theorem integrable_planarKernel_diag {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g) :
    Integrable (fun w : ℂ ↦ planarKernel N g w w) planarAreaMeasure := by
  have hfun (w : ℂ) : planarKernel N g w w =
      ∑ j ∈ Finset.range N, (1 / (planarMoment N g j : ℂ)) *
        (w ^ j * (starRingEnd ℂ w) ^ j * (boltzmannWeight N g w : ℂ)) := by
    simp only [planarKernel_def, mul_self_halfBoltzmannWeight, Finset.mul_sum, mul_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfun]
  refine integrable_finsetSum _ fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  exact (h.integrable_pow_mul_conj_pow (by omega)).const_mul _

/-- Dyson–Mehta one-variable integration identity for the determinantal ($\beta = 2$) kernel:
integrating the $(m + 1) \times (m + 1)$ kernel determinant over its last argument multiplies the
$m \times m$ determinant by $N - m$. -/
theorem integral_det_planarKernel_snoc {N m : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hm : m ≤ N) (z : Fin m → ℂ) :
    ∫ w : ℂ, (Matrix.of fun i j : Fin (m + 1) ↦
        planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z w i)
          (Fin.snoc (α := fun _ ↦ ℂ) z w j)).det ∂planarAreaMeasure =
      ((N - m : ℕ) : ℂ) * (Matrix.of fun i j : Fin m ↦ planarKernel N g (z i) (z j)).det := by
  let K (w : ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j ↦ planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z w i)
      (Fin.snoc (α := fun _ ↦ ℂ) z w j)
  let K0 : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ planarKernel N g (z i) (z j)
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hnotMem_last : Fin.last m ∉ Set.range emb := by
    rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
  have hterm_int (σ : Equiv.Perm (Fin (m + 1))) :
      Integrable (fun w : ℂ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (m + 1), K w (σ i) i)
        planarAreaMeasure := by
    refine Integrable.const_mul ?_ _
    by_cases hfix : σ (Fin.last m) = Fin.last m
    · let cval : ℂ := ∏ i : Fin m,
        planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z 0 (σ (Fin.castSucc i))) (z i)
      have hprod (w : ℂ) : (∏ i : Fin (m + 1), K w (σ i) i) = cval * planarKernel N g w w := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hne : σ (Fin.castSucc i) ≠ Fin.last m := fun heq ↦
            Fin.castSucc_ne_last i (σ.injective (heq.trans hfix.symm))
          have hlt : (σ (Fin.castSucc i)).1 < m :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.castSucc i)).2)
              (fun h' ↦ hne (Fin.ext h'))
          have hcs : σ (Fin.castSucc i) = Fin.castSucc ⟨(σ (Fin.castSucc i)).1, hlt⟩ := Fin.ext rfl
          change planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z w (σ (Fin.castSucc i)))
            (Fin.snoc (α := fun _ ↦ ℂ) z w (Fin.castSucc i)) =
            planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z 0 (σ (Fin.castSucc i))) (z i)
          rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · simp only [K, Matrix.of_apply, hfix, Fin.snoc_last]
      simp_rw [hprod]
      exact (integrable_planarKernel_diag h).const_mul cval
    · let a_idx : Fin (m + 1) := σ.symm (Fin.last m)
      have ha_ne : a_idx ≠ Fin.last m := fun heq ↦ hfix (by
        have h1 : σ a_idx = Fin.last m := σ.apply_symm_apply (Fin.last m)
        rwa [heq] at h1)
      have ha_lt : a_idx.1 < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a_idx.2) (fun h' ↦ ha_ne (Fin.ext h'))
      let a : Fin m := ⟨a_idx.1, ha_lt⟩
      have ha_eq : σ (Fin.castSucc a) = Fin.last m := by
        have : Fin.castSucc a = a_idx := Fin.ext rfl
        rw [this]; exact σ.apply_symm_apply (Fin.last m)
      have hb_lt : (σ (Fin.last m)).1 < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.last m)).2) (fun h' ↦ hfix (Fin.ext h'))
      let b : Fin m := ⟨(σ (Fin.last m)).1, hb_lt⟩
      have hb_eq : σ (Fin.last m) = Fin.castSucc b := Fin.ext rfl
      let cval : ℂ := ∏ i ∈ Finset.univ.erase a,
        planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z 0 (σ (Fin.castSucc i))) (z i)
      have hprod (w : ℂ) : (∏ i : Fin (m + 1), K w (σ i) i) =
          cval * (planarKernel N g (z b) w * planarKernel N g w (z a)) := by
        rw [Fin.prod_univ_castSucc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        have h1 : K w (σ (Fin.castSucc a)) (Fin.castSucc a) = planarKernel N g w (z a) := by
          simp only [K, Matrix.of_apply, ha_eq, Fin.snoc_last, Fin.snoc_castSucc]
        have h2 : K w (σ (Fin.last m)) (Fin.last m) = planarKernel N g (z b) w := by
          simp only [K, Matrix.of_apply, hb_eq, Fin.snoc_last, Fin.snoc_castSucc]
        have h3 : (∏ i ∈ Finset.univ.erase a, K w (σ (Fin.castSucc i)) (Fin.castSucc i)) =
            cval := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : σ (Fin.castSucc i) ≠ Fin.last m := fun heq ↦
            (Finset.mem_erase.mp hi).1
              (Fin.castSucc_injective m (σ.injective (heq.trans ha_eq.symm)))
          have hlt : (σ (Fin.castSucc i)).1 < m :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.castSucc i)).2)
              (fun h' ↦ hne (Fin.ext h'))
          have hcs : σ (Fin.castSucc i) = Fin.castSucc ⟨(σ (Fin.castSucc i)).1, hlt⟩ := Fin.ext rfl
          change planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z w (σ (Fin.castSucc i)))
            (Fin.snoc (α := fun _ ↦ ℂ) z w (Fin.castSucc i)) =
            planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) z 0 (σ (Fin.castSucc i))) (z i)
          rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [h1, h2, h3]; ring
      simp_rw [hprod]
      exact (integrable_planarKernel_prod h (z b) (z a)).const_mul cval
  change ∫ w : ℂ, (K w).det ∂planarAreaMeasure = ((N - m : ℕ) : ℂ) * K0.det
  simp_rw [Matrix.det_apply]
  rw [integral_finsetSum _ fun σ _ ↦ by
    simpa only [Units.smul_def, zsmul_eq_mul] using hterm_int σ]
  have hcast : ((N - m : ℕ) : ℂ) = (N : ℂ) - (m : ℂ) := Nat.cast_sub hm
  rw [hcast, sub_mul, ← Matrix.det_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m) = Fin.last m)]
  have hfix_sum :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m) = Fin.last m),
        ∫ w : ℂ, Equiv.Perm.sign σ • ∏ i : Fin (m + 1), K w (σ i) i ∂planarAreaMeasure) =
      (N : ℂ) * K0.det := by
    have hbij : (∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m) = Fin.last m),
          ∫ w : ℂ, Equiv.Perm.sign σ • ∏ i : Fin (m + 1), K w (σ i) i ∂planarAreaMeasure) =
        ∑ τ : Equiv.Perm (Fin m),
          ∫ w : ℂ, Equiv.Perm.sign (τ.viaFintypeEmbedding emb) •
            ∏ i : Fin (m + 1), K w (τ.viaFintypeEmbedding emb i) i ∂planarAreaMeasure := by
      refine (Finset.sum_bij (fun τ _ ↦ τ.viaFintypeEmbedding emb) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro τ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnotMem_last
      · intro τ₁ _ τ₂ _ hEq
        refine Equiv.ext fun i ↦ ?_
        have h1 := congrFun (congrArg DFunLike.coe hEq) (emb i)
        simp only [Equiv.Perm.viaFintypeEmbedding_apply_image] at h1
        exact emb.injective h1
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hlt (i : Fin m) : (σ (Fin.castSucc i)).1 < m := by
          have hne : σ (Fin.castSucc i) ≠ Fin.last m := fun heq ↦
            Fin.castSucc_ne_last i (σ.injective (heq.trans hσ.symm))
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ (Fin.castSucc i)).2)
            (fun h' ↦ hne (Fin.ext h'))
        let f : Fin m → Fin m := fun i ↦ ⟨(σ (Fin.castSucc i)).1, hlt i⟩
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          have hv : (σ (Fin.castSucc i)).1 = (σ (Fin.castSucc j)).1 := by
            simpa [f] using congrArg Fin.val hij
          exact Fin.castSucc_injective m (σ.injective (Fin.ext hv))
        let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨τ, Finset.mem_univ τ, Equiv.ext fun x ↦ ?_⟩
        cases x using Fin.lastCases with
        | last =>
          rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnotMem_last, hσ]
        | cast i =>
          have h1 : τ.viaFintypeEmbedding emb (emb i) = emb (τ i) :=
            Equiv.Perm.viaFintypeEmbedding_apply_image τ emb i
          exact h1.trans (Fin.ext rfl)
    rw [hbij, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod (w : ℂ) :
        Equiv.Perm.sign (τ.viaFintypeEmbedding emb) •
          ∏ i : Fin (m + 1), K w (τ.viaFintypeEmbedding emb i) i =
        (Equiv.Perm.sign τ • ∏ i : Fin m, K0 (τ i) i) * planarKernel N g w w := by
      rw [Equiv.Perm.viaFintypeEmbedding_sign, Fin.prod_univ_castSucc,
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnotMem_last]
      have hbody :
          (∏ i : Fin m, K w (τ.viaFintypeEmbedding emb (Fin.castSucc i)) (Fin.castSucc i)) =
          ∏ i : Fin m, K0 (τ i) i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have himg : τ.viaFintypeEmbedding emb (Fin.castSucc i) = Fin.castSucc (τ i) :=
          Equiv.Perm.viaFintypeEmbedding_apply_image τ emb i
        simp only [K, K0, Matrix.of_apply, himg, Fin.snoc_castSucc]
      rw [hbody, show K w (Fin.last m) (Fin.last m) = planarKernel N g w w by
        simp only [K, Matrix.of_apply, Fin.snoc_last],
        Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      ring
    simp_rw [hprod]
    rw [integral_const_mul, integral_planarKernel_diag h]; ring
  have hnonfix_sum :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ¬ σ (Fin.last m) = Fin.last m),
        ∫ w : ℂ, Equiv.Perm.sign σ • ∏ i : Fin (m + 1), K w (σ i) i ∂planarAreaMeasure) =
      -((m : ℂ) * K0.det) := by
    let mkPerm (p : Fin m × Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
      p.2.viaFintypeEmbedding emb * Equiv.swap (Fin.castSucc p.1) (Fin.last m)
    have hbij :
        (∑ σ ∈ Finset.univ.filter
          (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ¬ σ (Fin.last m) = Fin.last m),
            ∫ w : ℂ, Equiv.Perm.sign σ • ∏ i : Fin (m + 1), K w (σ i) i ∂planarAreaMeasure) =
        ∑ p : Fin m × Equiv.Perm (Fin m),
          ∫ w : ℂ, Equiv.Perm.sign (mkPerm p) •
            ∏ i : Fin (m + 1), K w (mkPerm p i) i ∂planarAreaMeasure := by
      refine (Finset.sum_bij (fun p _ ↦ mkPerm p) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · rintro ⟨a, τ⟩ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkPerm, Equiv.Perm.mul_apply,
          Equiv.swap_apply_right]
        rw [show Fin.castSucc a = emb a from rfl, Equiv.Perm.viaFintypeEmbedding_apply_image]
        exact Fin.castSucc_ne_last (τ a)
      · rintro ⟨a₁, τ₁⟩ _ ⟨a₂, τ₂⟩ _ hEq
        have hlast := congrFun (congrArg DFunLike.coe (congrArg Inv.inv hEq)) (Fin.last m)
        have hinv (a : Fin m) (τ : Equiv.Perm (Fin m)) :
            (mkPerm (a, τ))⁻¹ (Fin.last m) = Fin.castSucc a := by
          apply (mkPerm (a, τ)).symm_apply_eq.mpr
          change Fin.last m = (τ.viaFintypeEmbedding emb)
            (Equiv.swap (Fin.castSucc a) (Fin.last m) (Fin.castSucc a))
          rw [Equiv.swap_apply_left,
            Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnotMem_last]
        rw [hinv, hinv] at hlast
        obtain rfl : a₁ = a₂ := Fin.castSucc_injective m hlast
        have hτ : τ₁.viaFintypeEmbedding emb = τ₂.viaFintypeEmbedding emb :=
          mul_right_cancel hEq
        refine Prod.ext rfl (Equiv.ext fun i ↦ ?_)
        have hi := congrFun (congrArg DFunLike.coe hτ) (emb i)
        simp only [Equiv.Perm.viaFintypeEmbedding_apply_image] at hi
        exact emb.injective hi
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have ha_ne : σ.symm (Fin.last m) ≠ Fin.last m := fun heq ↦ hσ (by
          have h1 : σ (σ.symm (Fin.last m)) = Fin.last m := σ.apply_symm_apply (Fin.last m)
          rwa [heq] at h1)
        let a : Fin m := ⟨(σ.symm (Fin.last m)).1,
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm (Fin.last m)).2)
            (fun h' ↦ ha_ne (Fin.ext h'))⟩
        have ha_eq : σ (Fin.castSucc a) = Fin.last m := by
          have : Fin.castSucc a = σ.symm (Fin.last m) := Fin.ext rfl
          rw [this]; exact σ.apply_symm_apply (Fin.last m)
        let ρ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap (Fin.castSucc a) (Fin.last m)
        have hρ_last : ρ (Fin.last m) = Fin.last m := by simp [ρ, ha_eq]
        have hlt (i : Fin m) : (ρ (Fin.castSucc i)).1 < m := by
          have hne : ρ (Fin.castSucc i) ≠ Fin.last m := fun heq ↦
            Fin.castSucc_ne_last i (ρ.injective (heq.trans hρ_last.symm))
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ρ (Fin.castSucc i)).2)
            (fun h' ↦ hne (Fin.ext h'))
        let f : Fin m → Fin m := fun i ↦ ⟨(ρ (Fin.castSucc i)).1, hlt i⟩
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          have hv : (ρ (Fin.castSucc i)).1 = (ρ (Fin.castSucc j)).1 := by
            simpa [f] using congrArg Fin.val hij
          exact Fin.castSucc_injective m (ρ.injective (Fin.ext hv))
        let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨(a, τ), Finset.mem_univ _, ?_⟩
        have hlift : τ.viaFintypeEmbedding emb = ρ := Equiv.ext fun x ↦ by
          cases x using Fin.lastCases with
          | last =>
            rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnotMem_last, hρ_last]
          | cast i =>
            have h1 : τ.viaFintypeEmbedding emb (emb i) = emb (τ i) :=
              Equiv.Perm.viaFintypeEmbedding_apply_image τ emb i
            exact h1.trans (Fin.ext rfl)
        change τ.viaFintypeEmbedding emb * Equiv.swap (Fin.castSucc a) (Fin.last m) = σ
        rw [hlift]; simp [ρ]
    rw [hbij, Fintype.sum_prod_type]
    have hinner (a : Fin m) :
        (∑ τ : Equiv.Perm (Fin m),
          ∫ w : ℂ, Equiv.Perm.sign (mkPerm (a, τ)) •
            ∏ i : Fin (m + 1), K w (mkPerm (a, τ) i) i ∂planarAreaMeasure) =
        -K0.det := by
      rw [Matrix.det_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hsign : Equiv.Perm.sign (mkPerm (a, τ)) = -Equiv.Perm.sign τ := by
        rw [show mkPerm (a, τ) =
            τ.viaFintypeEmbedding emb * Equiv.swap (Fin.castSucc a) (Fin.last m) from rfl,
          map_mul, Equiv.Perm.viaFintypeEmbedding_sign,
          Equiv.Perm.sign_swap (Fin.castSucc_ne_last a), mul_neg_one]
      have hprod (w : ℂ) :
          Equiv.Perm.sign (mkPerm (a, τ)) • ∏ i : Fin (m + 1), K w (mkPerm (a, τ) i) i =
          -(Equiv.Perm.sign τ • ∏ i ∈ Finset.univ.erase a, K0 (τ i) i) *
            (planarKernel N g (z (τ a)) w * planarKernel N g w (z a)) := by
        rw [hsign, Fin.prod_univ_castSucc,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        have hlast : mkPerm (a, τ) (Fin.last m) = Fin.castSucc (τ a) := by
          simp only [mkPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact Equiv.Perm.viaFintypeEmbedding_apply_image τ emb a
        have ha : mkPerm (a, τ) (Fin.castSucc a) = Fin.last m := by
          simp only [mkPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb hnotMem_last
        have hbody : (∏ i ∈ Finset.univ.erase a,
              K w (mkPerm (a, τ) (Fin.castSucc i)) (Fin.castSucc i)) =
            ∏ i ∈ Finset.univ.erase a, K0 (τ i) i := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hia : Fin.castSucc i ≠ Fin.castSucc a := fun heq ↦
            (Finset.mem_erase.mp hi).1 (Fin.castSucc_injective m heq)
          have himg : mkPerm (a, τ) (Fin.castSucc i) = Fin.castSucc (τ i) := by
            simp only [mkPerm, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hia (Fin.castSucc_ne_last i)]
            exact Equiv.Perm.viaFintypeEmbedding_apply_image τ emb i
          simp only [K, K0, Matrix.of_apply, himg, Fin.snoc_castSucc]
        rw [hlast, ha, hbody]
        simp only [K, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last,
          Units.smul_def, Units.val_neg, Int.cast_neg, zsmul_eq_mul]
        ring
      simp_rw [hprod]
      rw [integral_const_mul, integral_planarKernel_mul h,
        ← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ K0 (τ i) i) (Finset.mem_univ a)]
      simp only [K0, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hfix_sum, hnonfix_sum, sub_eq_add_neg]

end Papers.arxiv_2206_08815
