/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03757.HpdScaling
public import Papers.arxiv_2209_03757.PerronWeightedRelaxation
public import Papers.arxiv_2209_03757.HMatrixRightJacobi
public import Papers.arxiv_2209_03757.HMatrixRelaxedRGS

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Intended-Domain Witnesses and Non-Vacuity Instantiations

Concrete non-degenerate intended-domain instantiations of the convergence theorems from Sections 2–4
of Andreas Frommer and Daniel B. Szyld, *On the Convergence of Randomized and Greedy Relaxation
Schemes for Solving Nonsingular Linear Systems of Equations* (`arXiv:2209.03757`):

1. **Complex non-diagonal HPD matrix** (`A_hpd : Matrix (Fin 2) (Fin 2) ℂ`): verifies `PosDef`,
   non-symmetry (`¬ IsSymm`), non-constant diagonal, strict superiority of optimal over uniform
   probabilities (`α_unif < α_opt`), randomized/greedy convergence bounds, and symmetric scaling.
2. **2D discrete Dirichlet variable-diffusion PDE matrix**
   (`A_diff : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ`): models `I + (τ / 2) B` on a `2 × 2`
   interior grid with non-constant diagonal `(2, 5/2, 3, 7/2)`, jointly satisfying `PosDef`,
   `IsHMatrix`, and `IsIrreducible`, instantiating both Section 2 HPD and Section 4 H-matrix
   Gauss–Seidel/Gauss–Southwell theorems.
3. **Complex non-Hermitian, non-diagonally-dominant irreducible H-matrix**
   (`Z : Matrix (Fin 2) (Fin 2) ℂ`): instantiates weighted-`ℓ¹` and H-matrix convergence theorems
   (including over-relaxation `ω = 19 / 18 > 1`).
4. **Reducible `3 × 3` H-matrix with nonzero Perron root** (`R : Matrix (Fin 3) (Fin 3) ℝ`):
   verifies `IsHMatrix`, reducibility (`¬ R.entrywiseAbs.IsIrreducible`), exact Jacobi Perron root
   `1 / 2`, and instantiates the `ε`-approximate Perron randomized convergence theorems with
   over-relaxation `ω = 5 / 4 > 1`.

## Main declarations

* `Papers.arxiv_2209_03757.gridDiffusionB`
* `Papers.arxiv_2209_03757.exists_complex_hpd_relaxation_witness`
* `Papers.arxiv_2209_03757.exists_diffusion_hpd_hMatrix_witness`
* `Papers.arxiv_2209_03757.exists_complex_nonDiagDom_hMatrix_relaxation_witness`
* `Papers.arxiv_2209_03757.exists_reducible_hMatrix_relaxation_witness`

## Source correspondence

Instantiates theorems from Sections 2–4 of
`randomized_greedy_rev.tex` (`arXiv:2209.03757`) on concrete
intended-domain matrices (`\ref{GS_hpd:thm}`, `\ref{H_conv:thm}`, `\ref{randomized_H_conv_w:thm}`,
`\ref{GS_H_conv:thm}`, `\ref{GS_H_conv2:thm}`, `\ref{relaxed_rGS_conv_th}`, and the diffusion
model `\eqref{the_system:eq}`–`\eqref{var_diffusion:eq}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_03757

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma finThree_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma complex_hpd_posDef :
    (Matrix.of ![![(2 : ℂ), 1 + Complex.I], ![1 - Complex.I, 4]]).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1 + Complex.I], ![1 - Complex.I, 4]]
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply, sub_eq_add_neg]
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hquad : RCLike.re (star x ⬝ᵥ (A *ᵥ x)) =
      ‖x 0 + (1 + Complex.I) * x 1‖ ^ 2 + ‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 := by
    have h2re : ((2 : ℂ)).re = 2 := by norm_num
    have h2im : ((2 : ℂ)).im = 0 := by norm_num
    have h4re : ((4 : ℂ)).re = 4 := by norm_num
    have h4im : ((4 : ℂ)).im = 0 := by norm_num
    simp only [dotProduct, mulVec, Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.re_to_complex, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Pi.star_apply, RCLike.star_def, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, h2re, h2im, h4re, h4im]
    ring
  have hpos_re : 0 < RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
    rw [hquad]
    rcases hne with h0 | h1
    · linarith [sq_nonneg ‖x 0 + (1 + Complex.I) * x 1‖,
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0), sq_nonneg ‖x 1‖]
    · linarith [sq_nonneg ‖x 0 + (1 + Complex.I) * x 1‖, sq_nonneg ‖x 0‖,
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)]
  exact RCLike.pos_iff.mpr ⟨hpos_re, RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)⟩

/-- **Complex non-diagonal HPD witness**: `A = ![![2, 1 + i], ![1 - i, 4]]` is Hermitian positive
definite over `ℂ`, non-symmetric (`A 0 1 ≠ A 1 0`), has distinct diagonal entries, exhibits a strict
rate gap `0 < α_unif < α_opt < 1`, satisfies both randomized and optimal greedy HPD bounds for all
`b, x₀` and `k`, and induces unit-diagonal scaled `G = D^{-1/2} A D^{-1/2}`. -/
theorem exists_complex_hpd_relaxation_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1 + Complex.I], ![1 - Complex.I, 4]]
    let ω : ℝ := 3 / 2
    ∃ hA : A.PosDef, ¬ A.IsSymm ∧ A 0 0 ≠ A 1 1 ∧
      0 < hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) ∧
      hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) < hpdOptAlpha A hA ω ∧
      hpdOptAlpha A hA ω < 1 ∧
      (diagInvSqrt A * A * diagInvSqrt A).PosDef ∧
      (∀ i : Fin 2, (diagInvSqrt A * A * diagInvSqrt A) i i = 1) ∧
      (∀ (b xStar x₀ : Fin 2 → ℂ) (k : ℕ), A *ᵥ xStar = b →
        let pOpt : Fin 2 → ℝ := fun i ↦ RCLike.re (A i i) / RCLike.re A.trace
        let hp0 : ∀ i, 0 ≤ pOpt i := fun i ↦ ((hpdRGSAlpha_opt_prob_spec hA ω).1 i).le
        let hp1 : ∑ i, pOpt i = 1 := (hpdRGSAlpha_opt_prob_spec hA ω).2.1
        let H := relaxedJacobiIter A (ω : ℂ)
        let c := (ω : ℂ) • (A.diagPart⁻¹ *ᵥ b)
        (∫ s, A.energyNorm (WithLp.toLp 2
            (randRelaxIter H c (fun n s ↦ s n) x₀ k s - xStar)) ^ 2
            ∂randChoiceMeasure pOpt hp0 hp1 ≤
          (1 - hpdOptAlpha A hA ω) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2) ∧
        (A.energyNorm (WithLp.toLp 2
            (greedyResidualSeq A H b c (fun i ↦ (Real.sqrt (RCLike.re (A i i)))⁻¹) x₀ k -
              xStar)) ^ 2 ≤
          (1 - hpdOptAlpha A hA ω) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2)) := by
  intro A ω
  have hA : A.PosDef := complex_hpd_posDef
  have hnotSymm : ¬ A.IsSymm := fun h ↦ by
    have h01 := congrArg Complex.im (congrFun (congrFun h 0) 1)
    simp [A] at h01
    norm_num at h01
  have hdiag_ne : A 0 0 ≠ A 1 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [A] at hre
  have hω : ω ∈ Set.Ioo (0 : ℝ) 2 := by norm_num [ω]
  have hunif_pos : 0 < hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) :=
    hpdRGSAlpha_pos hA hω (fun _ ↦ by norm_num)
  have hlt : hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) < hpdOptAlpha A hA ω := by
    simpa [Fintype.card_fin] using hpdRGSAlpha_uniform_lt_hpdOptAlpha hA hω ⟨0, 1, hdiag_ne⟩
  have hopt_lt : hpdOptAlpha A hA ω < 1 := by
    have htr : RCLike.re A.trace = 6 := by
      simp [A, trace, Fin.sum_univ_two]; norm_num
    rw [hpdOptAlpha_def, htr]
    have hω_lt : ω * (2 - ω) < 1 := by norm_num [ω]
    have hmin_le : hA.isHermitian.minEigenvalue ≤ 6 := by
      simpa only [htr] using posDef_minEigenvalue_le_re_trace hA
    nlinarith [hA.minEigenvalue_pos]
  refine ⟨hA, hnotSymm, hdiag_ne, hunif_pos, hlt, hopt_lt, posDef_diagScaled hA,
    fun i ↦ diagScaled_apply_self hA i, fun b xStar x₀ k hsol ↦ ⟨?_, ?_⟩⟩
  · exact integral_randRelaxIter_opt_energyNorm_sq_le_hpd hA ⟨hω.1.le, hω.2.le⟩ hsol x₀ k
  · have hβ : ∀ i : Fin 2, 0 < (Real.sqrt (RCLike.re (A i i)))⁻¹ :=
      fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (posDef_re_diag_pos hA i))
    have hres := energyNorm_sq_greedyResidualSeq_le_hpd hA ⟨hω.1.le, hω.2.le⟩ hβ hsol x₀ k
    rw [hpdGSWAlpha_opt_eq] at hres
    exact hres

/-- Finite-difference 2D discrete Dirichlet variable-diffusion matrix `B` on the `2 × 2` interior
grid `Fin 2 × Fin 2`, with distinct diagonal entries `(4, 6, 8, 10)` and `-1` at grid-adjacent
pairs. -/
@[expose] def gridDiffusionB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p = q then 4 + 2 * (2 * (p.1 : ℕ) + (p.2 : ℕ) : ℝ)
    else if (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) then -1 else 0

/-- Definitional expansion of `Matrix.gridDiffusionB`. -/
theorem gridDiffusionB_def :
    gridDiffusionB = Matrix.of fun p q ↦
      if p = q then 4 + 2 * (2 * (p.1 : ℕ) + (p.2 : ℕ) : ℝ)
      else if (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) then -1 else 0 := rfl

@[simp, grind =]
theorem gridDiffusionB_apply (p q : Fin 2 × Fin 2) :
    gridDiffusionB p q =
      if p = q then 4 + 2 * (2 * (p.1 : ℕ) + (p.2 : ℕ) : ℝ)
      else if (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) then -1 else 0 := rfl

private lemma gridDiffusionA_props :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1 + (1 / 4 : ℝ) • gridDiffusionB
    A.IsHermitian ∧ A.IsStrictlyRowDiagDominant ∧ A.IsStrictlyColDiagDominant ∧
      A.PosDef ∧ A.IsHMatrix ∧ A.entrywiseAbs.IsIrreducible := by
  intro A
  have hsymmB : ∀ p q, gridDiffusionB p q = gridDiffusionB q p := fun p q ↦ by
    rcases eq_or_ne p q with rfl | hpq
    · rfl
    · have hqp : q ≠ p := hpq.symm
      have hnb : ((p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) ↔
          ((q.1 ≠ p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 ≠ p.2)) := by
        simp [eq_comm]
      simp [hpq, hqp, hnb]
  have hsymm : A.IsSymm := by
    rw [Matrix.IsSymm]
    ext q p
    simp only [transpose_apply, A, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, hsymmB p q, eq_comm]
  have hHerm : A.IsHermitian := isHermitian_iff_isSymm.mpr hsymm
  have hdiag_ge : ∀ p : Fin 2 × Fin 2, 2 ≤ A p p := fun p ↦ by
    fin_cases p <;> simp [A] <;> norm_num
  have hoff_le : ∀ p : Fin 2 × Fin 2, A.offDiagRowSum p ≤ 1 / 2 := fun p ↦ by
    rw [offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ p), Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases p <;> simp [A] <;> norm_num
  have hrow : A.IsStrictlyRowDiagDominant := fun p ↦ by
    have h2 : 2 ≤ ‖A p p‖ := (hdiag_ge p).trans (le_abs_self _)
    linarith [hoff_le p]
  have hcol : A.IsStrictlyColDiagDominant :=
    isStrictlyColDiagDominant_iff_transpose.mpr (by rw [hsymm.eq]; exact hrow)
  have hPD : A.PosDef :=
    hHerm.posDef_of_isStrictlyRowDiagDominant
      (fun p ↦ by rw [RCLike.re_to_real]; linarith [hdiag_ge p]) hrow
  have hH : A.IsHMatrix := hrow.isHMatrix
  have hIrr : A.entrywiseAbs.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos A.entrywiseAbs_isEntrywiseNonneg]
    have hdiag_pos : ∀ p, 0 < A.entrywiseAbs p p := fun p ↦ by
      have hnonneg : 0 ≤ A p p := by linarith [hdiag_ge p]
      rw [entrywiseAbs_apply, Real.norm_of_nonneg hnonneg]
      linarith [hdiag_ge p]
    have hedge : ∀ p q, ((p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) →
        0 < A.entrywiseAbs p q := fun p q hnb ↦ by
      have hpq : p ≠ q := by
        rintro rfl
        rcases hnb with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h rfl
      rw [entrywiseAbs_apply]
      simp only [A, Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add, Matrix.smul_apply,
        smul_eq_mul, gridDiffusionB_apply, hpq, ↓reduceIte, hnb]
      norm_num
    intro p q
    by_cases h1 : ((p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) ∨ p = q
    · rcases h1 with hnb | rfl
      · exact ⟨1, zero_lt_one, by simpa using hedge p q hnb⟩
      · exact ⟨1, zero_lt_one, by simpa using hdiag_pos p⟩
    · refine ⟨2, by norm_num, ?_⟩
      let m : Fin 2 × Fin 2 := (q.1, p.2)
      have hpm : (p.1 ≠ m.1 ∧ p.2 = m.2) ∨ (p.1 = m.1 ∧ p.2 ≠ m.2) := Or.inl ⟨fun h ↦ by
        apply h1; by_cases h2 : p.2 = q.2
        · exact Or.inr (Prod.ext h h2)
        · exact Or.inl (Or.inr ⟨h, h2⟩), rfl⟩
      have hmq : (m.1 ≠ q.1 ∧ m.2 = q.2) ∨ (m.1 = q.1 ∧ m.2 ≠ q.2) := Or.inr ⟨rfl, fun h ↦ by
        apply h1; by_cases h1' : p.1 = q.1
        · exact Or.inr (Prod.ext h1' h)
        · exact Or.inl (Or.inl ⟨h1', h⟩)⟩
      rw [sq, Matrix.mul_apply]
      refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (A.entrywiseAbs_isEntrywiseNonneg p r)
        (A.entrywiseAbs_isEntrywiseNonneg r q)) ⟨m, Finset.mem_univ m,
          mul_pos (hedge p m hpm) (hedge m q hmq)⟩
  exact ⟨hHerm, hrow, hcol, hPD, hH, hIrr⟩

/-- **2D discrete Dirichlet variable-diffusion witness**: on `Fin 2 × Fin 2`, the finite-difference
matrix `A = 1 + (1 / 4) • gridDiffusionB` (modeling `I + (τ / 2) B` with variable diffusion and
distinct diagonal entries `(2, 5/2, 3, 7/2)`) is simultaneously HPD, an irreducible H-matrix, and
strictly column diagonally dominant, jointly instantiating Section 2 and Section 4 bounds. -/
theorem exists_diffusion_hpd_hMatrix_witness :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1 + (1 / 4 : ℝ) • gridDiffusionB
    ∃ (hPD : A.PosDef), A.IsHMatrix ∧
      A.entrywiseAbs.IsIrreducible ∧ A (0, 0) (0, 0) ≠ A (1, 1) (1, 1) ∧
      hpdRGSAlpha A hPD 1 (fun _ ↦ (4 : ℝ)⁻¹) < hpdOptAlpha A hPD 1 ∧
      (∀ j, 0 < ((1 : Fin 2 × Fin 2 → ℝ) ᵥ* A.comparisonMatrix) j) ∧
      (∀ (b xStar x₀ : Fin 2 × Fin 2 → ℝ) (k : ℕ), A *ᵥ xStar = b →
        A.energyNorm (WithLp.toLp 2
            (greedyResidualSeq A (relaxedJacobiIter A 1) b (A.diagPart⁻¹ *ᵥ b)
              (fun i ↦ (Real.sqrt (A i i))⁻¹) x₀ k - xStar)) ^ 2 ≤
          (1 - hpdOptAlpha A hPD 1) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2) ∧
      (∀ (b x₀ : Fin 2 × Fin 2 → ℝ) (k : ℕ),
        let u : Fin 2 × Fin 2 → ℝ := 1
        let ρTilde : Fin 2 × Fin 2 → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter A) j
        let αOpt : ℝ := (∑ l, (1 - ρTilde l)⁻¹)⁻¹
        weightedL1VecNorm u (vecResidual A b
            (greedyResidualSeq A A.jacobiIter b (A.diagPart⁻¹ *ᵥ b)
              (fun j ↦ (1 - ρTilde j) * u j) x₀ k)) ≤
          (1 - αOpt) ^ k * weightedL1VecNorm u (vecResidual A b x₀)) := by
  intro A
  obtain ⟨_, _, hcol, hPD, hH, hIrr⟩ := gridDiffusionA_props
  change A.PosDef at hPD
  change A.IsHMatrix at hH
  change A.entrywiseAbs.IsIrreducible at hIrr
  have hdiag_ne : A (0, 0) (0, 0) ≠ A (1, 1) (1, 1) := by
    simp [A]; norm_num
  have hgap : hpdRGSAlpha A hPD 1 (fun _ ↦ (4 : ℝ)⁻¹) < hpdOptAlpha A hPD 1 := by
    have h := hpdRGSAlpha_uniform_lt_hpdOptAlpha (A := A) hPD ⟨zero_lt_one, one_lt_two⟩
      ⟨(0, 0), (1, 1), hdiag_ne⟩
    rw [Fintype.card_prod, Fintype.card_fin] at h
    rw [show ((2 * 2 : ℕ) : ℝ)⁻¹ = (4 : ℝ)⁻¹ by norm_num] at h
    exact h
  have hcmp : ∀ j, 0 < ((1 : Fin 2 × Fin 2 → ℝ) ᵥ* A.comparisonMatrix) j :=
    isStrictlyColDiagDominant_iff_vecMul_comparisonMatrix_pos.mp hcol
  refine ⟨hPD, hH, hIrr, hdiag_ne, hgap, hcmp, fun b xStar x₀ k hsol ↦ ?_,
    fun b x₀ k ↦ ?_⟩
  · have hβ : ∀ i : Fin 2 × Fin 2, 0 < (Real.sqrt (RCLike.re (A i i)))⁻¹ :=
      fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (posDef_re_diag_pos hPD i))
    have hres := energyNorm_sq_greedyResidualSeq_le_hpd (A := A) hPD ⟨zero_le_one, one_le_two⟩
      hβ hsol x₀ k
    rw [hpdGSWAlpha_opt_eq] at hres
    simp only [RCLike.re_to_real, show (RCLike.ofReal (1 : ℝ) : ℝ) = 1 from rfl, one_smul] at hres
    exact hres
  · exact weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le hH
      (fun _ ↦ zero_lt_one) hcmp b x₀ k

private lemma norm_three_add_four_I : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
  have hsq : ‖(3 : ℂ) + 4 * Complex.I‖ ^ 2 = 25 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  nlinarith [norm_nonneg ((3 : ℂ) + 4 * Complex.I)]

private lemma complex_nonDiagDom_props :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 3 + 4 * Complex.I], ![1, 3]]
    let u : Fin 2 → ℝ := ![1, 2]
    Z.IsHMatrix ∧ Z.entrywiseAbs.IsIrreducible ∧
      (∀ i, 0 < u i) ∧ (∀ j, 0 < (u ᵥ* Z.comparisonMatrix) j) ∧
      weightedL1OpNorm u (rightJacobiIter Z) = 5 / 6 ∧
      perronRoot Z.jacobiIter.entrywiseAbs ≤ 5 / 6 := by
  intro Z u
  have h5 := norm_three_add_four_I
  have hZ : Z.IsHMatrix := by
    rw [isHMatrix_finTwo_iff]
    have h00 : ‖Z 0 0‖ = 3 := by simp [Z]
    have h11 : ‖Z 1 1‖ = 3 := by simp [Z]
    have h10 : ‖Z 1 0‖ = 1 := by simp [Z]
    have h01 : ‖Z 0 1‖ = 5 := by simpa [Z] using h5
    rw [h00, h01, h10, h11]; norm_num
  have hIrr : Z.entrywiseAbs.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos Z.entrywiseAbs_isEntrywiseNonneg]
    intro i j; fin_cases i <;> fin_cases j <;> refine ⟨1, zero_lt_one, ?_⟩ <;>
      simp [Z, h5]
  have hu : ∀ i, 0 < u i := fun i ↦ by rcases finTwo_eq i with rfl | rfl <;> norm_num [u]
  have hcmp : ∀ j, 0 < (u ᵥ* Z.comparisonMatrix) j := fun j ↦ by
    rcases finTwo_eq j with rfl | rfl
    · rw [vecMul, dotProduct, Fin.sum_univ_two, comparisonMatrix_apply_self,
        comparisonMatrix_apply_ne Z (by decide : (1 : Fin 2) ≠ 0)]
      simp [Z, u]; norm_num
    · rw [vecMul, dotProduct, Fin.sum_univ_two,
        comparisonMatrix_apply_ne Z (by decide : (0 : Fin 2) ≠ 1), comparisonMatrix_apply_self]
      simp [Z, u, h5]; norm_num
  have hcol0 : weightedL1ColSum u (rightJacobiIter Z) 0 = 2 / 3 := by
    rw [weightedL1ColSum_rightJacobiIter_eq (hZ.diag_ne_zero 0)]
    simp [Z, u, Fin.sum_univ_two]; norm_num
  have hcol1 : weightedL1ColSum u (rightJacobiIter Z) 1 = 5 / 6 := by
    rw [weightedL1ColSum_rightJacobiIter_eq (hZ.diag_ne_zero 1)]
    simp [Z, u, Fin.sum_univ_two, h5]; norm_num
  have hop : weightedL1OpNorm u (rightJacobiIter Z) = 5 / 6 := le_antisymm
    ((weightedL1OpNorm_le_iff u _).mpr ⟨by norm_num, fun j ↦ by
      rcases finTwo_eq j with rfl | rfl <;> [linarith [hcol0]; exact hcol1.le]⟩)
    (hcol1 ▸ weightedL1ColSum_le_weightedL1OpNorm u _ 1)
  have hρ_le : perronRoot Z.jacobiIter.entrywiseAbs ≤ 5 / 6 := by
    have hv_op : weightedL1OpNorm (fun i ↦ ‖Z i i‖ * u i) Z.jacobiIter = 5 / 6 := by
      rw [← weightedL1OpNorm_rightJacobiIter_eq_weightedL1OpNorm_diag_norm_jacobiIter
        hZ.diag_ne_zero u, hop]
    exact (perronRoot_entrywiseAbs_le_weightedL1OpNorm
      (fun i ↦ mul_pos (hZ.norm_diag_pos i) (hu i)) Z.jacobiIter).trans_eq hv_op
  exact ⟨hZ, hIrr, hu, hcmp, hop, hρ_le⟩

/-- **Complex non-Hermitian, non-diagonally-dominant irreducible H-matrix witness**:
`Z = ![![3, 3 + 4i], ![1, 3]]` is an irreducible non-Hermitian H-matrix failing both row and column
diagonal dominance; with `u = ![1, 2]` and `v = fun i ↦ ‖Z i i‖ * u i`, it instantiates Section 3
weighted-`ℓ¹` convergence, Section 4 unrelaxed Gauss–Seidel/Gauss–Southwell bounds, and Section 4
over-relaxed randomized Gauss–Seidel (`ω = 19 / 18 > 1`). -/
theorem exists_complex_nonDiagDom_hMatrix_relaxation_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 3 + 4 * Complex.I], ![1, 3]]
    let u : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := fun i ↦ ‖Z i i‖ * u i
    let ω : ℝ := 19 / 18
    Z.IsHMatrix ∧ Z.entrywiseAbs.IsIrreducible ∧
      ¬ Z.IsHermitian ∧ ¬ Z.IsRowDiagDominant ∧ ¬ Z.IsColDiagDominant ∧
      1 < ω ∧ ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot Z.jacobiIter.entrywiseAbs)) ∧
      weightedL1OpNorm u (rightJacobiIter Z) = 5 / 6 ∧
      weightedL1OpNorm v Z.jacobiIter = 5 / 6 ∧
      (∀ (b x₀ : Fin 2 → ℂ) (k : ℕ),
        let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
        let hp0 : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> simp [p]
        let hp1 : ∑ i, p i = 1 := by simp [Fin.sum_univ_two, p]; norm_num
        let γ : Fin 2 → ℝ := fun j ↦ (1 - weightedL1ColSum v Z.jacobiIter j)⁻¹
        let α := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
        ∫ s, weightedL1VecNorm v
            (precondResidual Z.jacobiIter (Z.diagPart⁻¹ *ᵥ b)
              (randRelaxIter Z.jacobiIter (Z.diagPart⁻¹ *ᵥ b) (fun n t ↦ t n) x₀ k s))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - α) ^ k * weightedL1VecNorm v (precondResidual Z.jacobiIter (Z.diagPart⁻¹ *ᵥ b) x₀)) ∧
      (∀ (b x₀ : Fin 2 → ℂ) (k : ℕ),
        let ρTilde : Fin 2 → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter Z) j
        let αOpt : ℝ := (∑ l, (1 - ρTilde l)⁻¹)⁻¹
        weightedL1VecNorm u (vecResidual Z b
            (greedyResidualSeq Z Z.jacobiIter b (Z.diagPart⁻¹ *ᵥ b)
              (fun j ↦ (1 - ρTilde j) * u j) x₀ k)) ≤
          (1 - αOpt) ^ k * weightedL1VecNorm u (vecResidual Z b x₀)) ∧
      ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
        ∀ (b x₀ : Fin 2 → ℂ) (k : ℕ),
          let ρω : ℝ := ω * perronRoot Z.jacobiIter.entrywiseAbs + |1 - ω|
          let αω := (1 - ρω) / 2
          ∫ s, weightedL1VecNorm w
              (vecResidual Z b (randRelaxIter (relaxedJacobiIter Z (ω : ℂ))
                ((ω : ℂ) • (Z.diagPart⁻¹ *ᵥ b)) (fun n t ↦ t n) x₀ k s))
              ∂(randChoiceMeasure (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun _ ↦ by norm_num)
                (by simp)) ≤
            (1 - αω) ^ k * weightedL1VecNorm w (vecResidual Z b x₀) := by
  intro Z u v ω
  obtain ⟨hZ, hIrr, hu, hcmp, hop_r, hρ_le⟩ := complex_nonDiagDom_props
  have hnotHerm : ¬ Z.IsHermitian := fun h ↦ by
    have h01 := congrArg Complex.re (h.apply 0 1)
    simp [Z] at h01
  have h5 := norm_three_add_four_I
  have hnotRow : ¬ Z.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0
    rw [offDiagRowSum_def, show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      Finset.sum_singleton] at h0
    have h01 : ‖Z 0 1‖ = 5 := by simpa [Z] using h5
    have h00 : ‖Z 0 0‖ = 3 := by simp [Z]
    linarith
  have hnotCol : ¬ Z.IsColDiagDominant := fun h ↦ by
    have h1 := h 1
    rw [offDiagColSum_def, show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton] at h1
    have h01 : ‖Z 0 1‖ = 5 := by simpa [Z] using h5
    have h11 : ‖Z 1 1‖ = 3 := by simp [Z]
    linarith
  have hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot Z.jacobiIter.entrywiseAbs)) := by
    refine ⟨by norm_num [ω], lt_of_lt_of_le (by norm_num [ω] : ω < 2 / (1 + 5 / 6)) ?_⟩
    exact div_le_div_of_nonneg_left (by norm_num)
      (by linarith [perronRoot_nonneg Z.jacobiIter.entrywiseAbs]) (by linarith)
  have hop_v : weightedL1OpNorm v Z.jacobiIter = 5 / 6 := by
    rw [← weightedL1OpNorm_rightJacobiIter_eq_weightedL1OpNorm_diag_norm_jacobiIter
      hZ.diag_ne_zero u, hop_r]
  obtain ⟨_, _, _, w, _, _, _, hw, hcanon⟩ :=
    exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_of_isIrreducible hZ hIrr hω
  refine ⟨hZ, hIrr, hnotHerm, hnotRow, hnotCol, by norm_num [ω], hω, hop_r, hop_v,
    fun b x₀ k ↦ ?_, fun b x₀ k ↦ ?_, w, hw, fun b x₀ k ↦ ?_⟩
  · exact integral_randRelaxIter_randChoiceMeasure_weightedL1_le
      (fun i ↦ mul_pos (hZ.norm_diag_pos i) (hu i)) (hop_v ▸ by norm_num)
      (Z.diagPart⁻¹ *ᵥ b) x₀ _ _ k
  · exact weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le hZ hu hcmp b x₀ k
  · have h := hcanon b x₀ (p := fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun _ ↦ by norm_num) (by simp) k
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
        (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
    rw [hinf, ← div_eq_mul_inv] at h
    exact h

private lemma reducible_finThree_props :
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 1], ![-1, 2, 0], ![0, 0, 3]]
    R.IsHMatrix ∧ ¬ R.entrywiseAbs.IsIrreducible ∧
      perronRoot R.jacobiIter.entrywiseAbs = 1 / 2 := by
  intro R
  have hcolDom : R.IsStrictlyColDiagDominant := fun j ↦ by
    rw [offDiagColSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_three]
    fin_cases j <;> simp [R]
  have hR : R.IsHMatrix := hcolDom.isHMatrix
  have hnotIrr : ¬ R.entrywiseAbs.IsIrreducible := fun hIrr ↦ by
    have hbirr := (isIrreducible_iff_isBlockIrreducible R.entrywiseAbs_isEntrywiseNonneg).mp hIrr
    refine hbirr.not_isBlockReducible ⟨{0, 1}, by simp, ?_, fun i hi j hj ↦ ?_⟩
    · intro huniv
      have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ 2
      simp at h2
    · have hi2 : i = 2 := by
        rcases finThree_eq i with rfl | rfl | rfl <;> simp at hi ⊢
      have hj01 : j = 0 ∨ j = 1 := by simpa using hj
      rcases hj01 with rfl | rfl <;> simp [hi2, R]
  have hcol : ∀ j : Fin 3, weightedL1ColSum (fun _ : Fin 3 ↦ (1 : ℝ)) R.jacobiIter j ≤ 1 / 2 :=
    fun j ↦ by
      fin_cases j <;>
        simp [weightedL1ColSum_def, Fin.sum_univ_three, R]
  have hle : perronRoot R.jacobiIter.entrywiseAbs ≤ 1 / 2 :=
    (perronRoot_entrywiseAbs_le_weightedL1OpNorm (fun _ ↦ zero_lt_one) R.jacobiIter).trans
      ((weightedL1OpNorm_le_iff _ _).mpr ⟨by norm_num, hcol⟩)
  have hge : 1 / 2 ≤ perronRoot R.jacobiIter.entrywiseAbs := by
    let y : Fin 3 → ℝ := ![1, 1, 0]
    have hy0 : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this
    have hmul : (1 / 2 : ℝ) • y ≤ R.jacobiIter.entrywiseAbs *ᵥ y := fun i ↦ by
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_three, entrywiseAbs_apply, R, y]
    have hsr := ofReal_le_spectralRadius_of_smul_le_mulVec
      R.jacobiIter.entrywiseAbs_isEntrywiseNonneg (fun i ↦ by fin_cases i <;> norm_num [y])
      hy0 hmul
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg _)] at hsr
    exact hsr
  exact ⟨hR, hnotIrr, le_antisymm hle hge⟩

/-- **Reducible `3 × 3` H-matrix witness with nonzero Perron root**:
`R = ![![2, -1, 1], ![-1, 2, 0], ![0, 0, 3]]` is a reducible H-matrix with exact Jacobi Perron
root `1 / 2`, instantiating both Section 3 (`\ref{randomized_H_conv_w:thm}`(ii)) and repaired
Section 4 (`\ref{relaxed_rGS_conv_th}`(ii)) for over-relaxation `ω = 5 / 4 > 1` and `ε = 1 / 16`.
-/
theorem exists_reducible_hMatrix_relaxation_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 1], ![-1, 2, 0], ![0, 0, 3]]
    let ω : ℝ := 5 / 4
    let ε : ℝ := 1 / 16
    R.IsHMatrix ∧
      ¬ R.entrywiseAbs.IsIrreducible ∧
      perronRoot R.jacobiIter.entrywiseAbs = 1 / 2 ∧
      1 < ω ∧ ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot R.jacobiIter.entrywiseAbs)) ∧
      ω * perronRoot R.jacobiIter.entrywiseAbs + |1 - ω| + ε < 1 ∧
      (∃ wε : Fin 3 → ℝ, (∀ i, 0 < wε i) ∧
        ∀ (c x₀ : Fin 3 → ℝ) (k : ℕ),
          let αε := (1 - (perronRoot R.jacobiIter.entrywiseAbs + ε)) / 3
          ∫ s, weightedL1VecNorm wε
              (precondResidual R.jacobiIter c (randRelaxIter R.jacobiIter c (fun n t ↦ t n) x₀ k s))
              ∂(randChoiceMeasure (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) (fun _ ↦ by norm_num)
                (by simp)) ≤
            (1 - αε) ^ k * weightedL1VecNorm wε (precondResidual R.jacobiIter c x₀)) ∧
      (∃ wω : Fin 3 → ℝ, (∀ i, 0 < wω i) ∧
        ∀ (b x₀ : Fin 3 → ℝ) (k : ℕ),
          let ρω : ℝ := ω * perronRoot R.jacobiIter.entrywiseAbs + |1 - ω|
          let αωε := (1 - ρω - ε) / 3
          ∫ s, weightedL1VecNorm wω
              (vecResidual R b (randRelaxIter (relaxedJacobiIter R ω) (ω • (R.diagPart⁻¹ *ᵥ b))
                (fun n t ↦ t n) x₀ k s))
              ∂(randChoiceMeasure (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) (fun _ ↦ by norm_num)
                (by simp)) ≤
            (1 - αωε) ^ k * weightedL1VecNorm wω (vecResidual R b x₀)) := by
  intro R ω ε
  obtain ⟨hR, hnotIrr, hρ⟩ := reducible_finThree_props
  have hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot R.jacobiIter.entrywiseAbs)) := by
    rw [hρ]; norm_num [ω]
  have hρε : ω * perronRoot R.jacobiIter.entrywiseAbs + |1 - ω| + ε < 1 := by
    rw [hρ, show |1 - ω| = 1 / 4 by norm_num [ω]]; norm_num [ω, ε]
  have hinf3 : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) = (3 : ℝ)⁻¹ :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
  obtain ⟨wε, hwε, _, _, hcanon1⟩ :=
    exists_pos_weightedL1_randChoiceMeasure_lt (H := R.jacobiIter) (ε := ε) (by norm_num [ε])
      (by rw [hρ]; norm_num [ε])
  obtain ⟨wω, hwω, hcanon2⟩ :=
    exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_lt hR hω (by norm_num [ε]) hρε
  refine ⟨hR, hnotIrr, hρ, by norm_num [ω], hω, hρε, ⟨wε, hwε, fun c x₀ k ↦ ?_⟩,
    ⟨wω, hwω, fun b x₀ k ↦ ?_⟩⟩
  · simpa only [hinf3, div_eq_mul_inv] using
      hcanon1 c x₀ (p := fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) (fun _ ↦ by norm_num) (by simp) k
  · have h := hcanon2 b x₀ (p := fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) (fun _ ↦ by norm_num) (by simp) k
    rw [hinf3, ← div_eq_mul_inv] at h
    exact h

end Papers.arxiv_2209_03757
