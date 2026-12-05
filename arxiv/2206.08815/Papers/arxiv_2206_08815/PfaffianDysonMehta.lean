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

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.Determinant.PfaffianPath
public import Papers.arxiv_2206_08815.CorrelationKernels

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algebraic Pfaffian Identities and Dyson–Mehta Recurrence ($\beta = 4$)

This module proves the algebraic two-row Pfaffian expansion, the Euler-type Pfaffian minor-sum
identity, and the one-variable Dyson–Mehta integration theorem for the planar symplectic
($\beta = 4$) correlation kernel matrix `symplecticKernelMatrix`.

## Main declarations

- `Papers.arxiv_2206_08815.symplecticKernelMatrix`,
  `Papers.arxiv_2206_08815.isAlternating_symplecticKernelMatrix`
- `Papers.arxiv_2206_08815.integral_pfaffian_symplecticKernelMatrix_snoc`

## Source correspondence

- `ABEv2.tex`, Section 2 (`\label{Var-finite-N}`, `\eqref{RNk Pfa}`,
  lines 950–1060).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-- The $2k \times 2k$ alternating correlation kernel matrix for the planar symplectic ($\beta = 4$)
Coulomb gas ensemble evaluated at $z = (z_0, \dots, z_{k-1})$ via the conjugation-paired tuple
$\zeta = (z_0, \bar{z}_0, \dots, z_{k-1}, \bar{z}_{k-1})$. -/
def symplecticKernelMatrix (N : ℕ) (g : ℝ → EReal) {k : ℕ} (z : Fin k → ℂ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
  let ζ := symplecticPairTuple z
  Matrix.of fun r s ↦
    ((halfBoltzmannWeight N g (ζ r) * halfBoltzmannWeight N g (ζ s) : ℝ) : ℂ) *
      skewPreKernel N g (ζ r) (ζ s)

theorem symplecticKernelMatrix_def (N : ℕ) (g : ℝ → EReal) {k : ℕ} (z : Fin k → ℂ) :
    symplecticKernelMatrix N g z =
      let ζ := symplecticPairTuple z
      Matrix.of fun r s ↦
        ((halfBoltzmannWeight N g (ζ r) * halfBoltzmannWeight N g (ζ s) : ℝ) : ℂ) *
          skewPreKernel N g (ζ r) (ζ s) := by rfl

@[simp, grind =]
theorem symplecticKernelMatrix_apply (N : ℕ) (g : ℝ → EReal) {k : ℕ} (z : Fin k → ℂ)
    (r s : Fin (2 * k)) :
    symplecticKernelMatrix N g z r s =
      ((halfBoltzmannWeight N g (symplecticPairTuple z r) *
          halfBoltzmannWeight N g (symplecticPairTuple z s) : ℝ) : ℂ) *
        skewPreKernel N g (symplecticPairTuple z r) (symplecticPairTuple z s) := by rfl

/-- The $2k \times 2k$ symplectic correlation kernel matrix is alternating. -/
theorem isAlternating_symplecticKernelMatrix (N : ℕ) (g : ℝ → EReal) {k : ℕ} (z : Fin k → ℂ) :
    (symplecticKernelMatrix N g z).IsAlternating := by
  refine Matrix.isAlternating_iff.mpr ⟨?_, fun r ↦ ?_⟩
  · ext r s
    rw [transpose_apply, Matrix.neg_apply, symplecticKernelMatrix_apply,
      symplecticKernelMatrix_apply, skewPreKernel_skew_symm, mul_neg,
      mul_comm (halfBoltzmannWeight N g (symplecticPairTuple z s))]
  · simp [symplecticKernelMatrix_apply]

private theorem integrable_symplecticKernel_conj_diag {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) :
    Integrable
      (fun w : ℂ ↦ (starRingEnd ℂ w - w) *
        (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
          skewPreKernel N g w (starRingEnd ℂ w)))
      planarAreaMeasure := by
  have hfun (w : ℂ) : (starRingEnd ℂ w - w) *
      (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
        skewPreKernel N g w (starRingEnd ℂ w)) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
          ((w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * l + 1) * (boltzmannWeight N g w : ℂ)) -
           (w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * l) * (boltzmannWeight N g w : ℂ)) -
           (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k + 2) * (boltzmannWeight N g w : ℂ)) +
           (w ^ (2 * l + 1) * (starRingEnd ℂ w) ^ (2 * k + 1) * (boltzmannWeight N g w : ℂ))) := by
    have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
    rw [halfBoltzmannWeight_conj, mul_self_halfBoltzmannWeight,
      skewPreKernel_def, skewPreKernelG_eq_double_sum hpos, skewPreKernelG_eq_double_sum hpos,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hp1 : (starRingEnd ℂ w) ^ (2 * l + 1) = (starRingEnd ℂ w) ^ (2 * l) * starRingEnd ℂ w :=
      pow_succ _ _
    have hp2 : w ^ (2 * k + 2) = w ^ (2 * k + 1) * w := pow_succ _ _
    have hp3 : (starRingEnd ℂ w) ^ (2 * k + 2) =
        (starRingEnd ℂ w) ^ (2 * k + 1) * starRingEnd ℂ w := pow_succ _ _
    have hp4 : w ^ (2 * l + 1) = w ^ (2 * l) * w := pow_succ _ _
    rw [hp1, hp2, hp3, hp4]; ring
  simp_rw [hfun]
  refine integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦ ?_
  have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
  exact ((((h.integrable_pow_mul_conj_pow (by omega)).sub
    (h.integrable_pow_mul_conj_pow (by omega))).sub
    (h.integrable_pow_mul_conj_pow (by omega))).add
    (h.integrable_pow_mul_conj_pow (by omega))).const_mul _

private theorem integrable_symplecticKernel_reproducing_integrand {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (u v : ℂ) :
    Integrable
      (fun w : ℂ ↦ (starRingEnd ℂ w - w) *
        ((((halfBoltzmannWeight N g u * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
            skewPreKernel N g u (starRingEnd ℂ w)) *
         (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ) *
            skewPreKernel N g w v) -
         (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
            skewPreKernel N g u w) *
         (((halfBoltzmannWeight N g (starRingEnd ℂ w) * halfBoltzmannWeight N g v : ℝ) : ℂ) *
            skewPreKernel N g (starRingEnd ℂ w) v)))
      planarAreaMeasure := by
  have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
  let c (k l : ℕ) : ℂ := ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ)
  let anti (a b : ℕ) (w : ℂ) : ℂ :=
    (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
      (w ^ a * (starRingEnd ℂ w) ^ b - w ^ b * (starRingEnd ℂ w) ^ a)
  have hint_anti (a b : ℕ) (hab : a + b + 2 < 4 * N ∨ a = b) :
      Integrable (anti a b) planarAreaMeasure := by
    rcases hab with hlt | rfl
    · have heq : anti a b = fun w : ℂ ↦
          (w ^ a * (starRingEnd ℂ w) ^ (b + 1) * (boltzmannWeight N g w : ℂ)) -
          (w ^ (a + 1) * (starRingEnd ℂ w) ^ b * (boltzmannWeight N g w : ℂ)) -
          (w ^ b * (starRingEnd ℂ w) ^ (a + 1) * (boltzmannWeight N g w : ℂ)) +
          (w ^ (b + 1) * (starRingEnd ℂ w) ^ a * (boltzmannWeight N g w : ℂ)) := by
        ext w; dsimp [anti]; simp only [pow_succ]; ring
      rw [heq]
      exact (((h.integrable_pow_mul_conj_pow (by omega)).sub
        (h.integrable_pow_mul_conj_pow (by omega))).sub
        (h.integrable_pow_mul_conj_pow (by omega))).add
        (h.integrable_pow_mul_conj_pow (by omega))
    · have hz : anti a a = fun _ ↦ 0 := by ext w; dsimp [anti]; ring
      rw [hz]; exact integrable_zero _ _ _
  have hκ (x y : ℂ) : skewPreKernel N g x y =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        c k l * (x ^ (2 * k + 1) * y ^ (2 * l) - y ^ (2 * k + 1) * x ^ (2 * l)) := by
    rw [skewPreKernel_def, skewPreKernelG_eq_double_sum hpos, skewPreKernelG_eq_double_sum hpos,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [c]; ring
  have hfun (w : ℂ) :
      (starRingEnd ℂ w - w) *
        ((((halfBoltzmannWeight N g u * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
            skewPreKernel N g u (starRingEnd ℂ w)) *
         (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ) *
            skewPreKernel N g w v) -
         (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
            skewPreKernel N g u w) *
         (((halfBoltzmannWeight N g (starRingEnd ℂ w) * halfBoltzmannWeight N g v : ℝ) : ℂ) *
            skewPreKernel N g (starRingEnd ℂ w) v)) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
      ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          (c k l * c k' l') *
          ((u ^ (2 * k + 1) * v ^ (2 * l')) * anti (2 * k' + 1) (2 * l) w -
           (u ^ (2 * k + 1) * v ^ (2 * k' + 1)) * anti (2 * l') (2 * l) w -
           (u ^ (2 * l) * v ^ (2 * l')) * anti (2 * k' + 1) (2 * k + 1) w +
           (u ^ (2 * l) * v ^ (2 * k' + 1)) * anti (2 * l') (2 * k + 1) w) := by
    have hmul : (halfBoltzmannWeight N g w : ℂ) * (halfBoltzmannWeight N g w : ℂ) =
        (boltzmannWeight N g w : ℂ) := by
      rw [← Complex.ofReal_mul, mul_self_halfBoltzmannWeight]
    have hfactor :
        (starRingEnd ℂ w - w) *
          ((((halfBoltzmannWeight N g u * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
              skewPreKernel N g u (starRingEnd ℂ w)) *
           (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ) *
              skewPreKernel N g w v) -
           (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
              skewPreKernel N g u w) *
           (((halfBoltzmannWeight N g (starRingEnd ℂ w) * halfBoltzmannWeight N g v : ℝ) : ℂ) *
              skewPreKernel N g (starRingEnd ℂ w) v)) =
        ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (skewPreKernel N g u (starRingEnd ℂ w) * skewPreKernel N g w v -
              skewPreKernel N g u w * skewPreKernel N g (starRingEnd ℂ w) v)) := by
      rw [halfBoltzmannWeight_conj]; push_cast
      linear_combination
        ((starRingEnd ℂ w - w) * (halfBoltzmannWeight N g u : ℂ) *
          (halfBoltzmannWeight N g v : ℂ) *
          (skewPreKernel N g u (starRingEnd ℂ w) * skewPreKernel N g w v -
            skewPreKernel N g u w * skewPreKernel N g (starRingEnd ℂ w) v)) * hmul
    rw [hfactor, hκ u (starRingEnd ℂ w), hκ w v, hκ u w, hκ (starRingEnd ℂ w) v]
    have hexpand_prod (a₁ b₁ a₂ b₂ : ℂ) :
        (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
            c k l * (a₁ ^ (2 * k + 1) * b₁ ^ (2 * l) - b₁ ^ (2 * k + 1) * a₁ ^ (2 * l))) *
        (∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
            c k' l' * (a₂ ^ (2 * k' + 1) * b₂ ^ (2 * l') - b₂ ^ (2 * k' + 1) * a₂ ^ (2 * l'))) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
          (c k l * c k' l') *
            ((a₁ ^ (2 * k + 1) * b₁ ^ (2 * l) - b₁ ^ (2 * k + 1) * a₁ ^ (2 * l)) *
             (a₂ ^ (2 * k' + 1) * b₂ ^ (2 * l') - b₂ ^ (2 * k' + 1) * a₂ ^ (2 * l'))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l' _ ↦ by ring
    rw [hexpand_prod, hexpand_prod, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    dsimp [anti]; ring
  simp_rw [hfun]
  refine integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
    integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦ ?_
  have hkN := Finset.mem_range.mp hk; have hlN := Finset.mem_range.mp hl
  have hk'N := Finset.mem_range.mp hk'; have hl'N := Finset.mem_range.mp hl'
  have h3 : (2 * k' + 1) + (2 * k + 1) + 2 < 4 * N ∨ 2 * k' + 1 = 2 * k + 1 := by omega
  exact ((((hint_anti _ _ (Or.inl (by omega))).const_mul _).sub
    ((hint_anti _ _ (Or.inl (by omega))).const_mul _)).sub
    ((hint_anti _ _ h3).const_mul _)).add
    ((hint_anti _ _ (Or.inl (by omega))).const_mul _) |>.const_mul _

private theorem integral_symplecticKernel_reproducing {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (u v : ℂ) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) *
      ((((halfBoltzmannWeight N g u * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
          skewPreKernel N g u (starRingEnd ℂ w)) *
       (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          skewPreKernel N g w v) -
       (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernel N g u w) *
       (((halfBoltzmannWeight N g (starRingEnd ℂ w) * halfBoltzmannWeight N g v : ℝ) : ℂ) *
          skewPreKernel N g (starRingEnd ℂ w) v)) ∂planarAreaMeasure =
    ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g v : ℝ) : ℂ) *
      skewPreKernel N g u v := by
  have hfun (w : ℂ) :
      (starRingEnd ℂ w - w) *
        ((((halfBoltzmannWeight N g u * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
            skewPreKernel N g u (starRingEnd ℂ w)) *
         (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g v : ℝ) : ℂ) *
            skewPreKernel N g w v) -
         (((halfBoltzmannWeight N g u * halfBoltzmannWeight N g w : ℝ) : ℂ) *
            skewPreKernel N g u w) *
         (((halfBoltzmannWeight N g (starRingEnd ℂ w) * halfBoltzmannWeight N g v : ℝ) : ℂ) *
            skewPreKernel N g (starRingEnd ℂ w) v)) =
      ((halfBoltzmannWeight N g u * halfBoltzmannWeight N g v : ℝ) : ℂ) *
        ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (skewPreKernel N g u (starRingEnd ℂ w) * skewPreKernel N g w v -
            skewPreKernel N g u w * skewPreKernel N g (starRingEnd ℂ w) v)) := by
    rw [halfBoltzmannWeight_conj]
    have hmul : (halfBoltzmannWeight N g w : ℂ) * (halfBoltzmannWeight N g w : ℂ) =
        (boltzmannWeight N g w : ℂ) := by
      rw [← Complex.ofReal_mul, mul_self_halfBoltzmannWeight]
    push_cast
    linear_combination
      ((starRingEnd ℂ w - w) * (halfBoltzmannWeight N g u : ℂ) * (halfBoltzmannWeight N g v : ℂ) *
        (skewPreKernel N g u (starRingEnd ℂ w) * skewPreKernel N g w v -
          skewPreKernel N g u w * skewPreKernel N g (starRingEnd ℂ w) v)) * hmul
  simp_rw [hfun]
  rw [integral_const_mul, integral_skewPreKernel_reproducing h u v]

private theorem symplecticPairTuple_cons {m : ℕ} (w : ℂ) (z : Fin m → ℂ) :
    (symplecticPairTuple (Fin.cons (α := fun _ ↦ ℂ) w z) 0 = w) ∧
    (symplecticPairTuple (Fin.cons (α := fun _ ↦ ℂ) w z) ⟨1, by omega⟩ = starRingEnd ℂ w) ∧
    (∀ r : Fin (2 * m),
      symplecticPairTuple (Fin.cons (α := fun _ ↦ ℂ) w z) ⟨r.1 + 2, by omega⟩ =
        symplecticPairTuple z r) := by
  refine ⟨?_, ?_, fun r ↦ ?_⟩
  · simpa [Fin.cons_zero] using
      symplecticPairTuple_two_mul (Fin.cons (α := fun _ ↦ ℂ) w z) 0
  · simpa [Fin.cons_zero] using
      symplecticPairTuple_two_mul_add_one (Fin.cons (α := fun _ ↦ ℂ) w z) 0
  · simp only [symplecticPairTuple_def, show (r.1 + 2) % 2 = r.1 % 2 by omega]
    have hdiv : (⟨(r.1 + 2) / 2, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨r.1 / 2, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    split_ifs
    · rw [hdiv, Fin.cons_succ]
    · rw [hdiv, Fin.cons_succ]

private theorem pfaffian_symplecticKernelMatrix_snoc_eq_cons (N : ℕ) (g : ℝ → EReal) {m : ℕ}
    (z : Fin m → ℂ) (w : ℂ) :
    (isAlternating_symplecticKernelMatrix N g (Fin.snoc (α := fun _ ↦ ℂ) z w)).pfaffian =
      (isAlternating_symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)).pfaffian := by
  let σ : Equiv.Perm (Fin (2 * (m + 1))) :=
    (Fin.last (2 * m + 1)).cycleRange * (Fin.last (2 * m + 1)).cycleRange
  have hsign : (Equiv.Perm.sign σ : ℂ) = 1 := by
    have hs : Equiv.Perm.sign σ = 1 := by
      rw [show σ = (Fin.last (2 * m + 1)).cycleRange * (Fin.last (2 * m + 1)).cycleRange from rfl,
        map_mul, Fin.sign_cycleRange, Fin.val_last, ← pow_add,
        show (2 * m + 1) + (2 * m + 1) = 2 * (2 * m + 1) by omega, pow_mul, neg_one_sq, one_pow]
    simp [hs]
  let P : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ :=
    (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ).submatrix id σ
  have hP_det : P.det = 1 := by
    rw [show P = (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ).submatrix id σ from rfl,
      Matrix.det_permute', Matrix.det_one, mul_one, hsign]
  have hσ_val (i : Fin (2 * (m + 1))) :
      (σ i).1 = if i.1 < 2 * m then i.1 + 2 else i.1 - 2 * m := by
    have hcyc (x : Fin (2 * (m + 1))) :
        ((Fin.last (2 * m + 1)).cycleRange x).1 =
          if x.1 < 2 * m + 1 then x.1 + 1 else 0 := by
      have hx := x.isLt
      by_cases hlt : x < Fin.last (2 * m + 1)
      · have hval : x.1 < 2 * m + 1 := Fin.lt_def.mp hlt
        rw [Fin.cycleRange_of_lt hlt, Fin.val_add_one_of_lt hlt]
        simp only [hval, ↓reduceIte]
      · have heq : x = Fin.last (2 * m + 1) := le_antisymm (Fin.le_last x) (not_lt.mp hlt)
        subst heq
        rw [Fin.cycleRange_self]
        simp
    have hi := i.isLt
    rw [show σ i = (Fin.last (2 * m + 1)).cycleRange ((Fin.last (2 * m + 1)).cycleRange i) from rfl,
      hcyc, hcyc]
    split_ifs <;> omega
  have hpair (i : Fin (2 * (m + 1))) :
      symplecticPairTuple (Fin.cons (α := fun _ ↦ ℂ) w z) (σ i) =
        symplecticPairTuple (Fin.snoc (α := fun _ ↦ ℂ) z w) i := by
    have hi := i.isLt
    by_cases hlt : i.1 < 2 * m
    · have hσi : σ i = ⟨i.1 + 2, by omega⟩ := Fin.ext (by rw [hσ_val]; simp [hlt])
      rw [hσi, (symplecticPairTuple_cons w z).2.2 ⟨i.1, hlt⟩]
      simp only [symplecticPairTuple_def]
      have hcs : (⟨i.1 / 2, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1 / 2, by omega⟩ :=
        Fin.ext rfl
      split_ifs
      · rw [hcs, Fin.snoc_castSucc]
      · rw [hcs, Fin.snoc_castSucc]
    · rcases (show i.1 = 2 * m ∨ i.1 = 2 * m + 1 by omega) with h0 | h1
      · have hσi : σ i = 0 := Fin.ext (by rw [hσ_val]; simp [h0])
        have hi0 : i = ⟨2 * (Fin.last m).1, by omega⟩ := Fin.ext (by simpa using h0)
        rw [hσi, (symplecticPairTuple_cons w z).1, hi0, symplecticPairTuple_two_mul, Fin.snoc_last]
      · have hσi : σ i = ⟨1, by omega⟩ := Fin.ext (by rw [hσ_val]; simp [hlt]; omega)
        have hi1 : i = ⟨2 * (Fin.last m).1 + 1, by omega⟩ := Fin.ext (by simpa using h1)
        rw [hσi, (symplecticPairTuple_cons w z).2.1, hi1, symplecticPairTuple_two_mul_add_one,
          Fin.snoc_last]
  have hcongr :
      Pᵀ * symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z) * P =
        symplecticKernelMatrix N g (Fin.snoc (α := fun _ ↦ ℂ) z w) := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, P, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, symplecticKernelMatrix_apply, hpair]
  have hpf := (isAlternating_symplecticKernelMatrix N g
    (Fin.cons (α := fun _ ↦ ℂ) w z)).pfaffian_congr P
  rw [Matrix.IsAlternating.pfaffian_eq_of_eq _
      (isAlternating_symplecticKernelMatrix N g (Fin.snoc (α := fun _ ↦ ℂ) z w)) rfl
      (fun i j ↦ congrFun (congrFun hcongr i) j), hP_det, one_mul] at hpf
  exact hpf

private lemma succAbove_succAbove_swap {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 1))
    (hba : b.1 < a.1) :
    ∃ (p : Fin (n + 2)) (q : Fin (n + 1)),
      p.1 = b.1 ∧ q.1 + 1 = a.1 ∧ p.1 ≤ q.1 ∧
      a.succAbove b = p ∧ p.succAbove q = a ∧
      ∀ j : Fin n, a.succAbove (b.succAbove j) = p.succAbove (q.succAbove j) := by
  let p : Fin (n + 2) := b.castSucc
  let q : Fin (n + 1) := ⟨a.1 - 1, by have := a.isLt; omega⟩
  refine ⟨p, q, rfl, by dsimp [q]; omega, by dsimp [p, q]; omega, ?_, ?_, fun j ↦ ?_⟩
  · apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, p, hba, ↓reduceIte]
  · apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, p, q,
      show ¬ (a.1 - 1 < b.1) by omega, ↓reduceIte, Fin.val_succ]
    omega
  · apply Fin.ext
    have hval (m : ℕ) (x : Fin (m + 1)) (y : Fin m) :
        (x.succAbove y : ℕ) = if y.1 < x.1 then y.1 else y.1 + 1 := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl
    rw [hval, hval, hval, hval]
    dsimp only [p, q, Fin.val_castSucc]
    split_ifs <;> omega

/-- Pure linear-algebraic two-row Pfaffian expansion along indices `0` and `1`. -/
private theorem pfaffian_two_row_expansion {R : Type*} [CommRing R] {m : ℕ}
    {M : Matrix (Fin (2 * (m + 1 + 1))) (Fin (2 * (m + 1 + 1))) R} (hM : M.IsAlternating) :
    hM.pfaffian =
      M 0 ⟨1, by omega⟩ *
        (hM.submatrix (fun i : Fin (2 * (m + 1)) ↦ ⟨i.1 + 2, by omega⟩)).pfaffian -
      ∑ p : Fin (2 * (m + 1)), ∑ q : Fin (2 * m + 1),
        if p.1 ≤ q.1 then
          (-1 : R) ^ (p.1 + q.1) *
            (M ⟨p.1 + 2, by omega⟩ ⟨1, by omega⟩ *
                M 0 ⟨(p.succAbove q).1 + 2, by
                  have hlt : (p.succAbove q).1 < 2 * (m + 1) := (p.succAbove q).isLt; omega⟩ -
             M ⟨p.1 + 2, by omega⟩ 0 *
                M ⟨1, by omega⟩ ⟨(p.succAbove q).1 + 2, by
                  have hlt : (p.succAbove q).1 < 2 * (m + 1) := (p.succAbove q).isLt; omega⟩) *
            ((hM.submatrix (fun i : Fin (2 * (m + 1)) ↦ ⟨i.1 + 2, by omega⟩)).submatrix
              (fun j : Fin (2 * m) ↦ p.succAbove (q.succAbove j))).pfaffian
        else 0 := by
  let shift2 : Fin (2 * (m + 1)) → Fin (2 * (m + 1 + 1)) := fun i ↦ ⟨i.1 + 2, by omega⟩
  let M0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := M.submatrix shift2 shift2
  have hM0 : M0.IsAlternating := hM.submatrix shift2
  rw [hM.pfaffian_succ, Fin.sum_univ_succ]
  have hfirst :
      (-1 : R) ^ ((0 : Fin (2 * (m + 1) + 1)) : ℕ) *
          M 0 (Fin.cast (by omega) (0 : Fin (2 * (m + 1) + 1)).succ) *
          (hM.submatrix (fun j : Fin (2 * (m + 1)) ↦
            Fin.cast (by omega) ((0 : Fin (2 * (m + 1) + 1)).succAbove j).succ)).pfaffian =
      M 0 ⟨1, by omega⟩ * hM0.pfaffian := by
    simp only [Fin.val_zero, pow_zero, one_mul]
    refine congrArg₂ (· * ·) rfl (Matrix.IsAlternating.pfaffian_eq_of_eq _ hM0 rfl fun a b ↦ ?_)
    have hidx (x : Fin (2 * (m + 1))) :
        (Fin.cast (by omega) ((0 : Fin (2 * (m + 1) + 1)).succAbove x).succ :
          Fin (2 * (m + 1 + 1))) = shift2 x := Fin.ext (by simp [shift2])
    change M (Fin.cast (by omega) ((0 : Fin (2 * (m + 1) + 1)).succAbove a).succ)
      (Fin.cast (by omega) ((0 : Fin (2 * (m + 1) + 1)).succAbove b).succ) =
      M (shift2 a) (shift2 b)
    rw [hidx a, hidx b]
  rw [hfirst, sub_eq_add_neg]
  congr 1
  have hstep (a : Fin (2 * (m + 1))) :
      (-1 : R) ^ (a.succ : ℕ) * M 0 (Fin.cast (by omega) a.succ.succ) *
          (hM.submatrix (fun j : Fin (2 * (m + 1)) ↦
            Fin.cast (by omega) (a.succ.succAbove j).succ)).pfaffian =
      ∑ b : Fin (2 * m + 1),
        (-1 : R) ^ (a.1 + 1 + b.1) *
          (M 0 (shift2 a) * M ⟨1, by omega⟩ (shift2 (a.succAbove b))) *
          (hM0.submatrix (fun j : Fin (2 * m) ↦ a.succAbove (b.succAbove j))).pfaffian := by
    rw [(hM.submatrix (fun j : Fin (2 * (m + 1)) ↦
        Fin.cast (by omega) (a.succ.succAbove j).succ)).pfaffian_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h0 : (Fin.cast (by omega) (a.succ.succAbove 0).succ : Fin (2 * (m + 1 + 1))) =
        ⟨1, by omega⟩ := Fin.ext (by
      have hza : a.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt a.succ 0 (Fin.succ_pos a)
      simp only [Fin.val_cast, Fin.val_succ, hza, Fin.val_zero])
    have hb : (Fin.cast (by omega)
        (a.succ.succAbove (Fin.cast (by omega) b.succ)).succ : Fin (2 * (m + 1 + 1))) =
        shift2 (a.succAbove b) := Fin.ext (by simp [shift2, Fin.succ_succAbove_succ])
    have hsub :
        ((hM.submatrix (fun j : Fin (2 * (m + 1)) ↦
            Fin.cast (by omega) (a.succ.succAbove j).succ)).submatrix
          (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (b.succAbove j).succ)).pfaffian =
        (hM0.submatrix (fun j : Fin (2 * m) ↦ a.succAbove (b.succAbove j))).pfaffian := by
      refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
      have hidx (x : Fin (2 * m)) :
          (Fin.cast (by omega)
            (a.succ.succAbove (Fin.cast (by omega) (b.succAbove x).succ)).succ :
              Fin (2 * (m + 1 + 1))) = shift2 (a.succAbove (b.succAbove x)) :=
        Fin.ext (by simp [shift2, Fin.succ_succAbove_succ])
      change M (Fin.cast (by omega)
          (a.succ.succAbove (Fin.cast (by omega) (b.succAbove i).succ)).succ)
        (Fin.cast (by omega)
          (a.succ.succAbove (Fin.cast (by omega) (b.succAbove j).succ)).succ) =
        M (shift2 (a.succAbove (b.succAbove i))) (shift2 (a.succAbove (b.succAbove j)))
      rw [hidx i, hidx j]
    have ha2 : (Fin.cast (by omega) a.succ.succ : Fin (2 * (m + 1 + 1))) = shift2 a :=
      Fin.ext (by simp [shift2])
    rw [Matrix.submatrix_apply, h0, hb, hsub, ha2, Fin.val_succ, pow_add]; ring
  simp_rw [hstep]
  let F (a : Fin (2 * (m + 1))) (b : Fin (2 * m + 1)) : R :=
    (-1 : R) ^ (a.1 + 1 + b.1) *
      (M 0 (shift2 a) * M ⟨1, by omega⟩ (shift2 (a.succAbove b))) *
      (hM0.submatrix (fun j : Fin (2 * m) ↦ a.succAbove (b.succAbove j))).pfaffian
  have hsplit : (∑ a : Fin (2 * (m + 1)), ∑ b : Fin (2 * m + 1), F a b) =
      (∑ a : Fin (2 * (m + 1)), ∑ b : Fin (2 * m + 1), if a.1 ≤ b.1 then F a b else 0) +
      (∑ a : Fin (2 * (m + 1)), ∑ b : Fin (2 * m + 1), if b.1 < a.1 then F a b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a.1 ≤ b.1
    · simp [hab, not_lt.mpr hab]
    · simp [hab, lt_of_not_ge hab]
  have hswap :
      (∑ a : Fin (2 * (m + 1)), ∑ b : Fin (2 * m + 1), if b.1 < a.1 then F a b else 0) =
      ∑ p : Fin (2 * (m + 1)), ∑ q : Fin (2 * m + 1),
        if p.1 ≤ q.1 then
          (-1 : R) ^ (p.1 + q.1) *
            (M 0 (shift2 (p.succAbove q)) * M ⟨1, by omega⟩ (shift2 p)) *
            (hM0.submatrix (fun j : Fin (2 * m) ↦ p.succAbove (q.succAbove j))).pfaffian
        else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (ab : Fin (2 * (m + 1)) × Fin (2 * m + 1)) hab ↦
        (ab.2.castSucc, ⟨ab.1.1 - 1, by
          have hlt : ab.2.1 < ab.1.1 := (Finset.mem_filter.mp hab).2
          have := ab.1.isLt; omega⟩)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hlt : b.1 < a.1 := (Finset.mem_filter.mp hab).2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Fin.val_castSucc]
      omega
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      have hlt₁ : (a₁, b₁).2.1 < (a₁, b₁).1.1 := (Finset.mem_filter.mp h₁).2
      have hlt₂ : (a₂, b₂).2.1 < (a₂, b₂).1.1 := (Finset.mem_filter.mp h₂).2
      have hb : b₁ = b₂ := Fin.castSucc_injective _ (congrArg Prod.fst hEq)
      have ha : (a₁, b₁).1.1 - 1 = (a₂, b₂).1.1 - 1 := congrArg (fun x ↦ x.2.1) hEq
      exact Prod.ext (Fin.ext (by omega)) hb
    · rintro ⟨p, q⟩ hpq
      have hle : p.1 ≤ q.1 := (Finset.mem_filter.mp hpq).2
      have hp : p.1 < 2 * m + 1 := by have := q.isLt; omega
      refine ⟨(⟨q.1 + 1, by have := q.isLt; omega⟩, ⟨p.1, hp⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
    · rintro ⟨a, b⟩ hab
      have hlt : b.1 < a.1 := (Finset.mem_filter.mp hab).2
      obtain ⟨p, q, hp, hq, _, hab_eq, hpq_eq, hsub⟩ := succAbove_succAbove_swap a b hlt
      have hp_eq : b.castSucc = p := Fin.ext hp.symm
      have hq_eq : (⟨a.1 - 1, by have := a.isLt; omega⟩ : Fin (2 * m + 1)) = q :=
        Fin.ext (by dsimp only; omega)
      dsimp only [F]
      rw [hp_eq, hq_eq, hab_eq, hpq_eq]
      have hpf :
          (hM0.submatrix (fun j : Fin (2 * m) ↦ a.succAbove (b.succAbove j))).pfaffian =
          (hM0.submatrix (fun j : Fin (2 * m) ↦ p.succAbove (q.succAbove j))).pfaffian :=
        Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ by
          change M0 (a.succAbove (b.succAbove i)) (a.succAbove (b.succAbove j)) =
            M0 (p.succAbove (q.succAbove i)) (p.succAbove (q.succAbove j))
          rw [hsub i, hsub j]
      rw [hpf, show a.1 + 1 + b.1 = (p.1 + q.1) + 2 by omega, pow_add,
        show a.1 - 1 = q.1 by omega]
      norm_num
  rw [hsplit, hswap, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hpq : p.1 ≤ q.1
  · simp only [hpq, ↓reduceIte, F, shift2]
    rw [show p.1 + 1 + q.1 = (p.1 + q.1) + 1 by omega, pow_succ,
      hM.apply_symm ⟨p.1 + 2, by omega⟩ ⟨1, by omega⟩,
      hM.apply_symm ⟨p.1 + 2, by omega⟩ 0]
    ring
  · simp [hpq]

private lemma fin_succAbove_val {n : ℕ} (x : Fin (n + 1)) (y : Fin n) :
    (x.succAbove y : ℕ) = if y.1 < x.1 then y.1 else y.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

private lemma euler_triple_r_eq (p1v qv rv : ℕ) :
    let kv : ℕ := if rv < p1v then rv else if rv + 1 < qv then rv + 1 else rv + 2
    (if kv < p1v then kv else if kv < qv then kv - 1 else kv - 2) = rv := by
  dsimp only; split_ifs <;> omega

private lemma euler_triple_idx_eq (m : ℕ)
    (k : Fin (2 * (m + 1) + 1)) (p' : Fin (2 * (m + 1))) (q' : Fin (2 * m + 1))
    (hle : p'.1 ≤ q'.1) (j : Fin (2 * m)) :
    let p₁ : Fin (2 * (m + 1) + 1) := k.succAbove p'
    let q : Fin (2 * (m + 1) + 1) := k.succAbove (p'.succAbove q')
    let r : Fin (2 * m + 1) :=
      ⟨if k.1 < p₁.1 then k.1 else if k.1 < q.1 then k.1 - 1 else k.1 - 2, by
        have hk := k.isLt
        have hp1 : p₁.1 = if p'.1 < k.1 then p'.1 else p'.1 + 1 := fin_succAbove_val k p'
        have hq0 : (p'.succAbove q').1 = q'.1 + 1 := by
          rw [fin_succAbove_val]; simp [show ¬ q'.1 < p'.1 by omega]
        have hq1 : q.1 = if q'.1 + 1 < k.1 then q'.1 + 1 else q'.1 + 2 := by
          dsimp only [q]; rw [fin_succAbove_val, hq0]
        rw [hp1, hq1]; split_ifs <;> omega⟩
    (Fin.cast (by omega)
      (k.succAbove (p'.succAbove (q'.succAbove j))).succ : Fin (2 * (m + 1 + 1))) =
    p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) (r.succAbove j).succ)) := by
  intro p₁ q r
  apply Fin.ext
  have hp1_val : p₁.1 = if p'.1 < k.1 then p'.1 else p'.1 + 1 := fin_succAbove_val k p'
  have hq0 : (p'.succAbove q').1 = q'.1 + 1 := by
    rw [fin_succAbove_val]; simp [show ¬ q'.1 < p'.1 by omega]
  have hq_val : q.1 = if q'.1 + 1 < k.1 then q'.1 + 1 else q'.1 + 2 := by
    dsimp only [q]; rw [fin_succAbove_val, hq0]
  have hr_val : r.1 = if k.1 < p₁.1 then k.1 else if k.1 < q.1 then k.1 - 1 else k.1 - 2 := rfl
  have h1 : (p'.succAbove (q'.succAbove j)).1 =
      if j.1 < p'.1 then j.1 else if j.1 < q'.1 then j.1 + 1 else j.1 + 2 := by
    rw [fin_succAbove_val, fin_succAbove_val]; split_ifs <;> omega
  have hL : (Fin.cast (by omega)
      (k.succAbove (p'.succAbove (q'.succAbove j))).succ : Fin (2 * (m + 1 + 1))).1 =
      (if (p'.succAbove (q'.succAbove j)).1 < k.1 then
        (p'.succAbove (q'.succAbove j)).1
      else (p'.succAbove (q'.succAbove j)).1 + 1) + 1 := by
    simp only [Fin.val_cast, Fin.val_succ, fin_succAbove_val]
  have hR :
      (p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) (r.succAbove j).succ))).1 =
      if (if (r.succAbove j).1 + 1 < q.1 then (r.succAbove j).1 + 1
          else (r.succAbove j).1 + 2) < p₁.1 + 1 then
        (if (r.succAbove j).1 + 1 < q.1 then (r.succAbove j).1 + 1
          else (r.succAbove j).1 + 2)
      else
        (if (r.succAbove j).1 + 1 < q.1 then (r.succAbove j).1 + 1
          else (r.succAbove j).1 + 2) + 1 := by
    simp only [fin_succAbove_val, Fin.val_cast, Fin.val_succ]
  have hR1 : (r.succAbove j).1 = if j.1 < r.1 then j.1 else j.1 + 1 := fin_succAbove_val _ _
  rw [hL, hR, h1, hR1]
  rcases le_or_gt k.1 p'.1 with hkp | hpk
  · have hp1' : p₁.1 = p'.1 + 1 := by rw [hp1_val]; split_ifs <;> omega
    have hq' : q.1 = q'.1 + 2 := by rw [hq_val]; split_ifs <;> omega
    have hr' : r.1 = k.1 := by rw [hr_val]; split_ifs <;> omega
    rw [hp1', hq', hr']; split_ifs <;> omega
  · rcases le_or_gt k.1 (q'.1 + 1) with hkq | hqk
    · have hp1' : p₁.1 = p'.1 := by rw [hp1_val]; split_ifs <;> omega
      have hq' : q.1 = q'.1 + 2 := by rw [hq_val]; split_ifs <;> omega
      have hr' : r.1 = k.1 - 1 := by rw [hr_val]; split_ifs <;> omega
      rw [hp1', hq', hr']; split_ifs <;> omega
    · have hp1' : p₁.1 = p'.1 := by rw [hp1_val]; split_ifs <;> omega
      have hq' : q.1 = q'.1 + 1 := by rw [hq_val]; split_ifs <;> omega
      have hr' : r.1 = k.1 - 2 := by rw [hr_val]; split_ifs <;> omega
      rw [hp1', hq', hr']; split_ifs <;> omega

/-- **Pfaffian Euler-type minor sum identity**: for any `2(m+1) × 2(m+1)` alternating matrix `A`
over a commutative ring `R`, summing `(-1)^(p + q) * A p (p.succAbove q)` times
`Pf(A \ {p, p.succAbove q})` over all `p.1 ≤ q.1` equals `(m + 1) * Pf(A)`. -/
private theorem pfaffian_euler_sum {R : Type*} [CommRing R] :
    ∀ (m : ℕ) {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hA : A.IsAlternating),
      (∑ p : Fin (2 * (m + 1)), ∑ q : Fin (2 * m + 1),
        if p.1 ≤ q.1 then
          (-1 : R) ^ (p.1 + q.1) * A p (p.succAbove q) *
            (hA.submatrix (fun j : Fin (2 * m) ↦ p.succAbove (q.succAbove j))).pfaffian
        else 0) = ((m + 1 : ℕ) : R) * hA.pfaffian
  | 0, A, hA => by
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Matrix.IsAlternating.pfaffian_one, Matrix.IsAlternating.pfaffian_zero]
  | m + 1, A, hA => by
    have hsplit0 :
        (∑ p : Fin (2 * (m + 1 + 1)), ∑ q : Fin (2 * (m + 1) + 1),
          if p.1 ≤ q.1 then
            (-1 : R) ^ (p.1 + q.1) * A p (p.succAbove q) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦ p.succAbove (q.succAbove j))).pfaffian
          else 0) =
        (∑ q : Fin (2 * (m + 1) + 1),
          if (0 : Fin (2 * (m + 1 + 1))).1 ≤ q.1 then
            (-1 : R) ^ ((0 : Fin (2 * (m + 1 + 1))).1 + q.1) *
              A 0 ((0 : Fin (2 * (m + 1 + 1))).succAbove q) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                (0 : Fin (2 * (m + 1 + 1))).succAbove (q.succAbove j))).pfaffian
          else 0) +
        ∑ p₁ : Fin (2 * (m + 1) + 1), ∑ q : Fin (2 * (m + 1) + 1),
          if p₁.succ.1 ≤ q.1 then
            (-1 : R) ^ (p₁.succ.1 + q.1) * A p₁.succ (p₁.succ.succAbove q) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                p₁.succ.succAbove (q.succAbove j))).pfaffian
          else 0 :=
      Fin.sum_univ_succ (n := 2 * (m + 1) + 1) (fun p : Fin (2 * (m + 1 + 1)) ↦
        ∑ q : Fin (2 * (m + 1) + 1),
          if p.1 ≤ q.1 then
            (-1 : R) ^ (p.1 + q.1) * A p (p.succAbove q) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦ p.succAbove (q.succAbove j))).pfaffian
          else 0)
    rw [hsplit0]
    have hp0 :
        (∑ q : Fin (2 * (m + 1) + 1),
          if (0 : Fin (2 * (m + 1 + 1))).1 ≤ q.1 then
            (-1 : R) ^ ((0 : Fin (2 * (m + 1 + 1))).1 + q.1) *
              A 0 ((0 : Fin (2 * (m + 1 + 1))).succAbove q) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                (0 : Fin (2 * (m + 1 + 1))).succAbove (q.succAbove j))).pfaffian
          else 0) = hA.pfaffian := by
      rw [hA.pfaffian_succ]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, zero_add, Fin.succAbove_zero]
      exact congrArg₂ (· * ·) rfl (Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun _ _ ↦ rfl)
    rw [hp0]
    have hrest :
        (∑ p₁ : Fin (2 * (m + 1) + 1), ∑ q : Fin (2 * (m + 1) + 1),
          if p₁.succ.1 ≤ q.1 then
            (-1 : R) ^ (p₁.succ.1 + q.1) * A p₁.succ (p₁.succ.succAbove q) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                p₁.succ.succAbove (q.succAbove j))).pfaffian
          else 0) = ((m + 1 : ℕ) : R) * hA.pfaffian := by
      have hexp (p₁ q : Fin (2 * (m + 1) + 1)) (hpq : p₁.succ.1 ≤ q.1) :
          (-1 : R) ^ (p₁.succ.1 + q.1) * A p₁.succ (p₁.succ.succAbove q) *
            (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
              p₁.succ.succAbove (q.succAbove j))).pfaffian =
          ∑ r : Fin (2 * m + 1),
            (-1 : R) ^ (p₁.1 + 1 + q.1 + r.1) *
              A 0 (p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) r.succ))) *
              A p₁.succ (p₁.succ.succAbove q) *
              (hA.submatrix (fun j : Fin (2 * m) ↦
                p₁.succ.succAbove (q.succAbove
                  (Fin.cast (by omega) (r.succAbove j).succ)))).pfaffian := by
        rw [(hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
          p₁.succ.succAbove (q.succAbove j))).pfaffian_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h0 : p₁.succ.succAbove (q.succAbove 0) = 0 := by
          have hqpos : 0 < q := Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by
            simp only [Fin.val_succ] at hpq; simp only [Fin.val_zero]; omega))
          have hq0 : q.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt q 0 hqpos
          rw [hq0, Fin.succAbove_of_castSucc_lt p₁.succ 0 (Fin.succ_pos p₁)]
          rfl
        have hsub :
            ((hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                p₁.succ.succAbove (q.succAbove j))).submatrix
              (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (r.succAbove j).succ)).pfaffian =
            (hA.submatrix (fun j : Fin (2 * m) ↦
              p₁.succ.succAbove (q.succAbove
                (Fin.cast (by omega) (r.succAbove j).succ)))).pfaffian :=
          Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ rfl
        rw [Matrix.submatrix_apply, h0, hsub, Fin.val_succ, pow_add]; ring
      rw [hA.pfaffian_succ, Finset.mul_sum]
      have hrhs (k : Fin (2 * (m + 1) + 1)) :
          ((m + 1 : ℕ) : R) *
            ((-1 : R) ^ k.1 * A 0 (Fin.cast (by omega) k.succ) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                Fin.cast (by omega) (k.succAbove j).succ)).pfaffian) =
          ∑ p' : Fin (2 * (m + 1)), ∑ q' : Fin (2 * m + 1),
            if p'.1 ≤ q'.1 then
              (-1 : R) ^ (k.1 + p'.1 + q'.1) *
                A 0 (Fin.cast (by omega) k.succ) *
                A (Fin.cast (by omega) (k.succAbove p').succ)
                  (Fin.cast (by omega) (k.succAbove (p'.succAbove q')).succ) *
                (hA.submatrix (fun j : Fin (2 * m) ↦
                  Fin.cast (by omega) (k.succAbove (p'.succAbove (q'.succAbove j))).succ)).pfaffian
            else 0 := by
        have hih := pfaffian_euler_sum m
          (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦ Fin.cast (by omega) (k.succAbove j).succ))
        rw [show ((m + 1 : ℕ) : R) *
            ((-1 : R) ^ k.1 * A 0 (Fin.cast (by omega) k.succ) *
              (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                Fin.cast (by omega) (k.succAbove j).succ)).pfaffian) =
            ((-1 : R) ^ k.1 * A 0 (Fin.cast (by omega) k.succ)) *
              (((m + 1 : ℕ) : R) *
                (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                  Fin.cast (by omega) (k.succAbove j).succ)).pfaffian) by ring,
          ← hih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        split_ifs
        · simp only [Matrix.submatrix_apply]
          have hsub :
              ((hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                  Fin.cast (by omega) (k.succAbove j).succ)).submatrix
                (fun j : Fin (2 * m) ↦ p'.succAbove (q'.succAbove j))).pfaffian =
              (hA.submatrix (fun j : Fin (2 * m) ↦
                Fin.cast (by omega) (k.succAbove (p'.succAbove (q'.succAbove j))).succ)).pfaffian :=
            Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ rfl
          rw [hsub, pow_add, pow_add]; ring
        · simp
      simp_rw [hrhs]
      have hlhs :
          (∑ p₁ : Fin (2 * (m + 1) + 1), ∑ q : Fin (2 * (m + 1) + 1),
            if p₁.succ.1 ≤ q.1 then
              (-1 : R) ^ (p₁.succ.1 + q.1) * A p₁.succ (p₁.succ.succAbove q) *
                (hA.submatrix (fun j : Fin (2 * (m + 1)) ↦
                  p₁.succ.succAbove (q.succAbove j))).pfaffian
            else 0) =
          ∑ p₁ : Fin (2 * (m + 1) + 1), ∑ q : Fin (2 * (m + 1) + 1), ∑ r : Fin (2 * m + 1),
            if p₁.succ.1 ≤ q.1 then
              (-1 : R) ^ (p₁.1 + 1 + q.1 + r.1) *
                A 0 (p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) r.succ))) *
                A p₁.succ (p₁.succ.succAbove q) *
                (hA.submatrix (fun j : Fin (2 * m) ↦
                  p₁.succ.succAbove (q.succAbove
                    (Fin.cast (by omega) (r.succAbove j).succ)))).pfaffian
            else 0 := by
        refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hpq : p₁.succ.1 ≤ q.1
        · simp only [hpq, ↓reduceIte, hexp p₁ q hpq]
        · simp only [hpq, ↓reduceIte, Finset.sum_const_zero]
      rw [hlhs]
      simp_rw [← Finset.sum_product']
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij
        (fun (x : Fin (2 * (m + 1) + 1) × Fin (2 * (m + 1)) × Fin (2 * m + 1)) hx ↦
          let k := x.1
          let p' := x.2.1
          let q' := x.2.2
          let p₁ : Fin (2 * (m + 1) + 1) := k.succAbove p'
          let q : Fin (2 * (m + 1) + 1) := k.succAbove (p'.succAbove q')
          let r : Fin (2 * m + 1) :=
            ⟨if k.1 < p₁.1 then k.1 else if k.1 < q.1 then k.1 - 1 else k.1 - 2, by
              have hle : p'.1 ≤ q'.1 := (Finset.mem_filter.mp hx).2
              have hk := k.isLt; have hp' := p'.isLt; have hq' := q'.isLt
              have hp1 : p₁.1 = if p'.1 < k.1 then p'.1 else p'.1 + 1 := fin_succAbove_val k p'
              have hq0 : (p'.succAbove q').1 = q'.1 + 1 := by
                rw [fin_succAbove_val]; simp [show ¬ q'.1 < p'.1 by omega]
              have hq1 : q.1 = if q'.1 + 1 < k.1 then q'.1 + 1 else q'.1 + 2 := by
                dsimp only [q]; rw [fin_succAbove_val, hq0]
              rw [hp1, hq1]; split_ifs <;> omega⟩
          (p₁, q, r)) ?_ ?_ ?_ ?_
      · rintro ⟨k, p', q'⟩ hx
        have hle : p'.1 ≤ q'.1 := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Fin.val_succ]
        have hq0 : (p'.succAbove q').1 = q'.1 + 1 := by
          rw [fin_succAbove_val]; simp [show ¬ q'.1 < p'.1 by omega]
        rw [fin_succAbove_val, fin_succAbove_val, hq0]; split_ifs <;> omega
      · rintro ⟨k₁, p'₁, q'₁⟩ hx₁ ⟨k₂, p'₂, q'₂⟩ hx₂ hEq
        have hle₁ : p'₁.1 ≤ q'₁.1 := (Finset.mem_filter.mp hx₁).2
        have hle₂ : p'₂.1 ≤ q'₂.1 := (Finset.mem_filter.mp hx₂).2
        have hp1_eq : k₁.succAbove p'₁ = k₂.succAbove p'₂ :=
          congrArg (fun t ↦ t.1) hEq
        have hq_eq : k₁.succAbove (p'₁.succAbove q'₁) = k₂.succAbove (p'₂.succAbove q'₂) :=
          congrArg (fun t ↦ t.2.1) hEq
        have hr_eq : (if k₁.1 < (k₁.succAbove p'₁).1 then k₁.1
              else if k₁.1 < (k₁.succAbove (p'₁.succAbove q'₁)).1 then k₁.1 - 1 else k₁.1 - 2) =
            (if k₂.1 < (k₂.succAbove p'₂).1 then k₂.1
              else if k₂.1 < (k₂.succAbove (p'₂.succAbove q'₂)).1 then k₂.1 - 1 else k₂.1 - 2) :=
          congrArg (fun t ↦ t.2.2.1) hEq
        have hne1p : k₁.1 ≠ (k₁.succAbove p'₁).1 := fun h ↦
          Fin.succAbove_ne k₁ p'₁ (Fin.ext h.symm)
        have hne1q : k₁.1 ≠ (k₁.succAbove (p'₁.succAbove q'₁)).1 := fun h ↦
          Fin.succAbove_ne k₁ (p'₁.succAbove q'₁) (Fin.ext h.symm)
        have hne2p : k₂.1 ≠ (k₂.succAbove p'₂).1 := fun h ↦
          Fin.succAbove_ne k₂ p'₂ (Fin.ext h.symm)
        have hne2q : k₂.1 ≠ (k₂.succAbove (p'₂.succAbove q'₂)).1 := fun h ↦
          Fin.succAbove_ne k₂ (p'₂.succAbove q'₂) (Fin.ext h.symm)
        have hp1_veq : (k₁.succAbove p'₁).1 = (k₂.succAbove p'₂).1 := congrArg Fin.val hp1_eq
        have hq_veq : (k₁.succAbove (p'₁.succAbove q'₁)).1 =
            (k₂.succAbove (p'₂.succAbove q'₂)).1 := congrArg Fin.val hq_eq
        rw [← hp1_veq] at hne2p hr_eq
        rw [← hq_veq] at hne2q hr_eq
        have hq0 : (p'₁.succAbove q'₁).1 = q'₁.1 + 1 := by
          rw [fin_succAbove_val]; simp [show ¬ q'₁.1 < p'₁.1 by omega]
        have hpq1 : (k₁.succAbove p'₁).1 < (k₁.succAbove (p'₁.succAbove q'₁)).1 := by
          rw [fin_succAbove_val, fin_succAbove_val, hq0]; split_ifs <;> omega
        have hk : k₁ = k₂ := Fin.ext (by split_ifs at hr_eq <;> omega)
        subst hk
        have hp' : p'₁ = p'₂ := Fin.succAbove_right_injective hp1_eq
        subst hp'
        have hq' : q'₁ = q'₂ :=
          Fin.succAbove_right_injective (Fin.succAbove_right_injective hq_eq)
        subst hq'; rfl
      · rintro ⟨p₁, q, r⟩ hx
        have hpq : p₁.1 + 1 ≤ q.1 := by
          simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Fin.val_succ] using hx
        have hp1_lt := p₁.isLt; have hq_lt := q.isLt; have hr_lt := r.isLt
        let kv : ℕ := if r.1 < p₁.1 then r.1 else if r.1 + 1 < q.1 then r.1 + 1 else r.1 + 2
        let pv : ℕ := if p₁.1 < kv then p₁.1 else p₁.1 - 1
        let qv : ℕ := if q.1 < kv then q.1 - 1 else q.1 - 2
        let k : Fin (2 * (m + 1) + 1) := ⟨kv, by dsimp [kv]; split_ifs <;> omega⟩
        let p' : Fin (2 * (m + 1)) := ⟨pv, by dsimp [pv, kv]; split_ifs <;> omega⟩
        let q' : Fin (2 * m + 1) := ⟨qv, by dsimp [qv, kv]; split_ifs <;> omega⟩
        have hle_pq : p'.1 ≤ q'.1 := by dsimp [p', q', pv, qv, kv]; split_ifs <;> omega
        have hq0 : (p'.succAbove q').1 = q'.1 + 1 := by
          rw [fin_succAbove_val]; simp [show ¬ q'.1 < p'.1 by omega]
        have hp1' : (k.succAbove p').1 = p₁.1 := by
          rw [fin_succAbove_val]; dsimp only [k, p', pv, kv]; split_ifs <;> omega
        have hq'v : (k.succAbove (p'.succAbove q')).1 = q.1 := by
          rw [fin_succAbove_val, hq0]; dsimp only [k, q', qv, kv]; split_ifs <;> omega
        refine ⟨(k, p', q'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_pq⟩, ?_⟩
        refine Prod.ext (Fin.ext hp1') (Prod.ext (Fin.ext hq'v) (Fin.ext ?_))
        change (if k.1 < (k.succAbove p').1 then k.1
            else if k.1 < (k.succAbove (p'.succAbove q')).1 then k.1 - 1 else k.1 - 2) = r.1
        rw [hp1', hq'v]; exact euler_triple_r_eq p₁.1 q.1 r.1
      · rintro ⟨k, p', q'⟩ hx
        have hle : p'.1 ≤ q'.1 := (Finset.mem_filter.mp hx).2
        have hk := k.isLt; have hp' := p'.isLt; have hq' := q'.isLt
        let p₁ : Fin (2 * (m + 1) + 1) := k.succAbove p'
        let q : Fin (2 * (m + 1) + 1) := k.succAbove (p'.succAbove q')
        have hp1_val : p₁.1 = if p'.1 < k.1 then p'.1 else p'.1 + 1 := fin_succAbove_val k p'
        have hq0 : (p'.succAbove q').1 = q'.1 + 1 := by
          rw [fin_succAbove_val]; simp [show ¬ q'.1 < p'.1 by omega]
        have hq_val : q.1 = if q'.1 + 1 < k.1 then q'.1 + 1 else q'.1 + 2 := by
          dsimp only [q]; rw [fin_succAbove_val, hq0]
        let r : Fin (2 * m + 1) :=
          ⟨if k.1 < p₁.1 then k.1 else if k.1 < q.1 then k.1 - 1 else k.1 - 2, by
            rw [hp1_val, hq_val]; split_ifs <;> omega⟩
        have hr_val : r.1 = if k.1 ≤ p'.1 then k.1 else if k.1 ≤ q'.1 + 1 then k.1 - 1
            else k.1 - 2 := by
          dsimp only [r]; rw [hp1_val, hq_val]; split_ifs <;> omega
        have hsign :
            (-1 : R) ^ (k.1 + p'.1 + q'.1) = (-1 : R) ^ (p₁.1 + 1 + q.1 + r.1) := by
          have hparity : (k.1 + p'.1 + q'.1) % 2 = (p₁.1 + 1 + q.1 + r.1) % 2 := by
            rw [hp1_val, hq_val, hr_val]; split_ifs <;> omega
          rw [← Nat.div_add_mod (k.1 + p'.1 + q'.1) 2,
            ← Nat.div_add_mod (p₁.1 + 1 + q.1 + r.1) 2,
            pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow,
            one_mul, one_mul, hparity]
        have hk_eq :
            Fin.cast (by omega) k.succ =
              p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) r.succ)) := by
          apply Fin.ext
          simp only [Fin.val_cast, Fin.val_succ, fin_succAbove_val]
          rw [hp1_val, hq_val, hr_val]
          split_ifs <;> omega
        have hp_eq : Fin.cast (by omega) (k.succAbove p').succ = p₁.succ :=
          Fin.ext (by simp [p₁])
        have hq_eq :
            Fin.cast (by omega) (k.succAbove (p'.succAbove q')).succ =
              p₁.succ.succAbove q := by
          apply Fin.ext
          change q.1 + 1 = (p₁.succ.succAbove q).1
          simp only [fin_succAbove_val, Fin.val_succ, hp1_val, hq_val]; split_ifs <;> omega
        have hsub_eq :
            (hA.submatrix (fun j : Fin (2 * m) ↦
              Fin.cast (by omega) (k.succAbove (p'.succAbove (q'.succAbove j))).succ)).pfaffian =
            (hA.submatrix (fun j : Fin (2 * m) ↦
              p₁.succ.succAbove (q.succAbove
                (Fin.cast (by omega) (r.succAbove j).succ)))).pfaffian := by
          refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
          change A (Fin.cast (by omega) (k.succAbove (p'.succAbove (q'.succAbove a))).succ)
              (Fin.cast (by omega) (k.succAbove (p'.succAbove (q'.succAbove b))).succ) =
            A (p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) (r.succAbove a).succ)))
              (p₁.succ.succAbove (q.succAbove (Fin.cast (by omega) (r.succAbove b).succ)))
          rw [euler_triple_idx_eq m k p' q' hle a, euler_triple_idx_eq m k p' q' hle b]
        dsimp only
        rw [hsign, hk_eq, hp_eq, hq_eq, hsub_eq]
    rw [hrest]; push_cast; ring

/-- Dyson–Mehta one-variable integration identity for the symplectic ($\beta = 4$) Pfaffian kernel:
integrating $(\bar{w} - w)\,\mathrm{Pf}[\mathcal{K}_N(z_0, \dots, z_{m-1}, w)]$ over
$w \in \mathbb{C}$ with respect to `planarAreaMeasure` multiplies
$\mathrm{Pf}[\mathcal{K}_N(z_0, \dots, z_{m-1})]$ by $N - m$. -/
theorem integral_pfaffian_symplecticKernelMatrix_snoc {N m : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hm : m ≤ N) (z : Fin m → ℂ) :
    ∫ w : ℂ, (starRingEnd ℂ w - w) *
        (isAlternating_symplecticKernelMatrix N g (Fin.snoc (α := fun _ ↦ ℂ) z w)).pfaffian
      ∂planarAreaMeasure =
      ((N - m : ℕ) : ℂ) * (isAlternating_symplecticKernelMatrix N g z).pfaffian := by
  simp_rw [pfaffian_symplecticKernelMatrix_snoc_eq_cons]
  cases m with
  | zero =>
    have hpf (w : ℂ) :
        (isAlternating_symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)).pfaffian =
        (boltzmannWeight N g w : ℂ) * skewPreKernel N g w (starRingEnd ℂ w) := by
      have h1 : (1 : Fin (2 * 1)) = ⟨1, by omega⟩ := rfl
      rw [Matrix.IsAlternating.pfaffian_one, symplecticKernelMatrix_apply, h1,
        (symplecticPairTuple_cons w z).1, (symplecticPairTuple_cons w z).2.1,
        halfBoltzmannWeight_conj, mul_self_halfBoltzmannWeight]
    simp_rw [hpf, ← mul_assoc]
    rw [integral_skewPreKernel_conj_diag h, Matrix.IsAlternating.pfaffian_zero, mul_one,
      Nat.sub_zero]
  | succ m' =>
    let K0 := symplecticKernelMatrix N g z
    have hK0 : K0.IsAlternating := isAlternating_symplecticKernelMatrix N g z
    let ζ := symplecticPairTuple z
    have hcons_sub (w : ℂ) :
        ((isAlternating_symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)).submatrix
          (fun i : Fin (2 * (m' + 1)) ↦ ⟨i.1 + 2, by omega⟩)).pfaffian = hK0.pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ hK0 rfl fun a b ↦ by
        change symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z) ⟨a.1 + 2, by omega⟩
          ⟨b.1 + 2, by omega⟩ = K0 a b
        simp only [symplecticKernelMatrix_apply, (symplecticPairTuple_cons w z).2.2, K0]
    have hcons_sub2 (w : ℂ) (p : Fin (2 * (m' + 1))) (q : Fin (2 * m' + 1)) :
        (((isAlternating_symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)).submatrix
            (fun i : Fin (2 * (m' + 1)) ↦ ⟨i.1 + 2, by omega⟩)).submatrix
          (fun j : Fin (2 * m') ↦ p.succAbove (q.succAbove j))).pfaffian =
        (hK0.submatrix (fun j : Fin (2 * m') ↦ p.succAbove (q.succAbove j))).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
        have ha : (p.succAbove (q.succAbove a)).1 < 2 * (m' + 1) :=
          (p.succAbove (q.succAbove a)).isLt
        have hb : (p.succAbove (q.succAbove b)).1 < 2 * (m' + 1) :=
          (p.succAbove (q.succAbove b)).isLt
        change symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)
          ⟨(p.succAbove (q.succAbove a)).1 + 2, by omega⟩
          ⟨(p.succAbove (q.succAbove b)).1 + 2, by omega⟩ =
          K0 (p.succAbove (q.succAbove a)) (p.succAbove (q.succAbove b))
        simp only [symplecticKernelMatrix_apply, (symplecticPairTuple_cons w z).2.2, K0]
    have hfun (w : ℂ) :
        (starRingEnd ℂ w - w) *
          (isAlternating_symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)).pfaffian =
        hK0.pfaffian *
          ((starRingEnd ℂ w - w) *
            (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
              skewPreKernel N g w (starRingEnd ℂ w))) -
        ∑ p : Fin (2 * (m' + 1)), ∑ q : Fin (2 * m' + 1),
          if p.1 ≤ q.1 then
            ((-1 : ℂ) ^ (p.1 + q.1) *
              (hK0.submatrix (fun j : Fin (2 * m') ↦ p.succAbove (q.succAbove j))).pfaffian) *
              ((starRingEnd ℂ w - w) *
                ((((halfBoltzmannWeight N g (ζ p) *
                      halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
                    skewPreKernel N g (ζ p) (starRingEnd ℂ w)) *
                 (((halfBoltzmannWeight N g w *
                      halfBoltzmannWeight N g (ζ (p.succAbove q)) : ℝ) : ℂ) *
                    skewPreKernel N g w (ζ (p.succAbove q))) -
                 (((halfBoltzmannWeight N g (ζ p) * halfBoltzmannWeight N g w : ℝ) : ℂ) *
                    skewPreKernel N g (ζ p) w) *
                 (((halfBoltzmannWeight N g (starRingEnd ℂ w) *
                      halfBoltzmannWeight N g (ζ (p.succAbove q)) : ℝ) : ℂ) *
                    skewPreKernel N g (starRingEnd ℂ w) (ζ (p.succAbove q)))))
          else 0 := by
      rw [pfaffian_two_row_expansion
          (isAlternating_symplecticKernelMatrix N g (Fin.cons (α := fun _ ↦ ℂ) w z)),
        hcons_sub w, mul_sub, Finset.mul_sum]
      congr 1
      · simp only [symplecticKernelMatrix_apply, (symplecticPairTuple_cons w z).1,
          (symplecticPairTuple_cons w z).2.1]
        ring
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hpq : p.1 ≤ q.1
        · simp only [hpq, ↓reduceIte, hcons_sub2 w p q, symplecticKernelMatrix_apply,
            (symplecticPairTuple_cons w z).1, (symplecticPairTuple_cons w z).2.1,
            (symplecticPairTuple_cons w z).2.2, ζ]
          ring
        · simp [hpq]
    simp_rw [hfun]
    have hint1 : Integrable (fun w : ℂ ↦ hK0.pfaffian *
        ((starRingEnd ℂ w - w) *
          (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
            skewPreKernel N g w (starRingEnd ℂ w)))) planarAreaMeasure :=
      (integrable_symplecticKernel_conj_diag h).const_mul _
    have hint2 (p : Fin (2 * (m' + 1))) (q : Fin (2 * m' + 1)) :
        Integrable (fun w : ℂ ↦ if p.1 ≤ q.1 then
          ((-1 : ℂ) ^ (p.1 + q.1) *
            (hK0.submatrix (fun j : Fin (2 * m') ↦ p.succAbove (q.succAbove j))).pfaffian) *
            ((starRingEnd ℂ w - w) *
              ((((halfBoltzmannWeight N g (ζ p) *
                    halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
                  skewPreKernel N g (ζ p) (starRingEnd ℂ w)) *
               (((halfBoltzmannWeight N g w *
                    halfBoltzmannWeight N g (ζ (p.succAbove q)) : ℝ) : ℂ) *
                  skewPreKernel N g w (ζ (p.succAbove q))) -
               (((halfBoltzmannWeight N g (ζ p) * halfBoltzmannWeight N g w : ℝ) : ℂ) *
                  skewPreKernel N g (ζ p) w) *
               (((halfBoltzmannWeight N g (starRingEnd ℂ w) *
                    halfBoltzmannWeight N g (ζ (p.succAbove q)) : ℝ) : ℂ) *
                  skewPreKernel N g (starRingEnd ℂ w) (ζ (p.succAbove q)))))
          else 0) planarAreaMeasure := by
      by_cases hpq : p.1 ≤ q.1
      · simp only [hpq, ↓reduceIte]
        exact (integrable_symplecticKernel_reproducing_integrand h (ζ p)
          (ζ (p.succAbove q))).const_mul _
      · simp only [hpq, ↓reduceIte]; exact integrable_zero _ _ _
    rw [integral_sub hint1 (integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
        hint2 p q),
      integral_const_mul,
      integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint2 p q]
    have hdiag :
        ∫ w : ℂ, (starRingEnd ℂ w - w) *
          (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
            skewPreKernel N g w (starRingEnd ℂ w)) ∂planarAreaMeasure = (N : ℂ) := by
      have heq : (fun w : ℂ ↦ (starRingEnd ℂ w - w) *
          (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
            skewPreKernel N g w (starRingEnd ℂ w))) =
          fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            skewPreKernel N g w (starRingEnd ℂ w) := by
        ext w; rw [halfBoltzmannWeight_conj, mul_self_halfBoltzmannWeight, mul_assoc]
      rw [heq, integral_skewPreKernel_conj_diag h]
    rw [hdiag]
    have hsum_eval :
        (∑ p : Fin (2 * (m' + 1)), ∫ w : ℂ, ∑ q : Fin (2 * m' + 1),
          (if p.1 ≤ q.1 then
            ((-1 : ℂ) ^ (p.1 + q.1) *
              (hK0.submatrix (fun j : Fin (2 * m') ↦ p.succAbove (q.succAbove j))).pfaffian) *
              ((starRingEnd ℂ w - w) *
                ((((halfBoltzmannWeight N g (ζ p) *
                      halfBoltzmannWeight N g (starRingEnd ℂ w) : ℝ) : ℂ) *
                    skewPreKernel N g (ζ p) (starRingEnd ℂ w)) *
                 (((halfBoltzmannWeight N g w *
                      halfBoltzmannWeight N g (ζ (p.succAbove q)) : ℝ) : ℂ) *
                    skewPreKernel N g w (ζ (p.succAbove q))) -
                 (((halfBoltzmannWeight N g (ζ p) * halfBoltzmannWeight N g w : ℝ) : ℂ) *
                    skewPreKernel N g (ζ p) w) *
                 (((halfBoltzmannWeight N g (starRingEnd ℂ w) *
                      halfBoltzmannWeight N g (ζ (p.succAbove q)) : ℝ) : ℂ) *
                    skewPreKernel N g (starRingEnd ℂ w) (ζ (p.succAbove q)))))
          else 0) ∂planarAreaMeasure) =
        ((m' + 1 : ℕ) : ℂ) * hK0.pfaffian := by
      rw [← pfaffian_euler_sum m' hK0]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum _ fun q _ ↦ hint2 p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hpq : p.1 ≤ q.1
      · simp only [hpq, ↓reduceIte]
        rw [integral_const_mul, integral_symplecticKernel_reproducing h]
        simp only [K0, symplecticKernelMatrix_apply, ζ]; ring
      · simp [hpq]
    rw [hsum_eval, Nat.cast_sub hm]; ring

end Papers.arxiv_2206_08815
