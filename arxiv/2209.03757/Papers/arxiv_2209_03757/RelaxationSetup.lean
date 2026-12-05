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

public import Papers.arxiv_2209_03757.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Foundational Lemmas for Randomized, Greedy, and Sequential Relaxation Schemes

Structural lemmas, recurrences, cyclic Gauss–Seidel equivalence, stochastic expectation
identities, and the Kaczmarz row-projection identity for Andreas Frommer and Daniel B. Szyld,
*On the Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
Systems of Equations* (`arXiv:2209.03757`).

## Main declarations

* `Papers.arxiv_2209_03757.vecResidual_eq_mulVec_sub`,
  `Papers.arxiv_2209_03757.precondResidual_eq_inv_mulVec_vecResidual`,
  `Papers.arxiv_2209_03757.precondResidual_eq_inv_mul_mulVec_sub`,
  `Papers.arxiv_2209_03757.splittingIterMatrix_mulVec_add_eq_iff`,
  `Papers.arxiv_2209_03757.relaxStep_eq_add_single`,
  `Papers.arxiv_2209_03757.precondResidual_relaxStep`,
  `Papers.arxiv_2209_03757.precondResidual_relaxStep_apply`,
  `Papers.arxiv_2209_03757.vecResidual_relaxStep`: splitting fixed-point characterization and
  one-step relaxation recurrences.
* `Papers.arxiv_2209_03757.seqRelaxIter_card_eq_gaussSeidelStep`,
  `Papers.arxiv_2209_03757.seqRelaxIter_mul_card_eq_iterate_gaussSeidelStep`: cyclic equivalence
  between sequential Jacobi coordinate relaxation and forward Gauss–Seidel sweeps.
* `Papers.arxiv_2209_03757.isWeightedResidualGreedy_greedyResidualSeq`,
  `Papers.arxiv_2209_03757.isWeightedPrecondGreedy_greedyPrecondSeq`: greedy pick properties of
  canonical greedy sequences.
* `Papers.arxiv_2209_03757.iIndepFun_randChoiceMeasure`,
  `Papers.arxiv_2209_03757.map_eval_randChoiceMeasure`,
  `Papers.arxiv_2209_03757.randRelaxIter_eq_randRelaxEval`,
  `Papers.arxiv_2209_03757.condExp_randRelaxIter_eq`,
  `Papers.arxiv_2209_03757.integral_randRelaxIter_succ_eq`,
  `Papers.arxiv_2209_03757.integral_randRelaxIter_le_pow`: i.i.d. product measure properties,
  conditional and unconditional one-step expectation identities, and iterated contraction.
* `Papers.arxiv_2209_03757.mulVec_kaczmarzRelaxStep_apply_self`: Kaczmarz row-projection
  identity over `RCLike 𝕜`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal

/-! ### 1. Linear and preconditioned residuals and single-coordinate relaxation -/

section ResidualsAndRelaxStep

variable {ι R : Type*}

/-- When `A *ᵥ xStar = b`, the residual `vecResidual A b x` equals `A *ᵥ (xStar - x)`. -/
theorem vecResidual_eq_mulVec_sub [Fintype ι] [NonAssocRing R] {A : Matrix ι ι R}
    {b xStar : ι → R} (hsol : A *ᵥ xStar = b) (x : ι → R) :
    vecResidual A b x = A *ᵥ (xStar - x) := by
  rw [vecResidual_def, ← hsol, mulVec_sub]

/-- For a matrix splitting `A = M - N` with `H = M⁻¹ * N` and `c = M⁻¹ *ᵥ b`, the preconditioned
residual equals `M⁻¹ *ᵥ (b - A *ᵥ x)`. -/
theorem precondResidual_eq_inv_mulVec_vecResidual [Fintype ι] [DecidableEq ι] [CommRing R]
    {A M N : Matrix ι ι R} (hsplit : A.IsMatrixSplitting M N) (b x : ι → R) :
    precondResidual (splittingIterMatrix M N) (M⁻¹ *ᵥ b) x = M⁻¹ *ᵥ vecResidual A b x := by
  rw [precondResidual_def, one_sub_splittingIterMatrix hsplit, vecResidual_def, mulVec_sub,
    mulVec_mulVec]

/-- For a matrix splitting `A = M - N`, `precondResidual H c x = (M⁻¹ * A) *ᵥ (xStar - x)` when
`A *ᵥ xStar = b`. -/
theorem precondResidual_eq_inv_mul_mulVec_sub [Fintype ι] [DecidableEq ι] [CommRing R]
    {A M N : Matrix ι ι R} (hsplit : A.IsMatrixSplitting M N) {b xStar : ι → R}
    (hsol : A *ᵥ xStar = b) (x : ι → R) :
    precondResidual (splittingIterMatrix M N) (M⁻¹ *ᵥ b) x = (M⁻¹ * A) *ᵥ (xStar - x) := by
  rw [precondResidual_eq_inv_mulVec_vecResidual hsplit, vecResidual_eq_mulVec_sub hsol,
    mulVec_mulVec]

/-- Fixed points of the affine splitting iteration `H *ᵥ x + M⁻¹ *ᵥ b = x` coincide with
solutions of `A *ᵥ x = b`. -/
theorem splittingIterMatrix_mulVec_add_eq_iff [Fintype ι] [DecidableEq ι] [CommRing R]
    {A M N : Matrix ι ι R} (hsplit : A.IsMatrixSplitting M N) (b x : ι → R) :
    splittingIterMatrix M N *ᵥ x + M⁻¹ *ᵥ b = x ↔ A *ᵥ x = b := by
  rw [← splittingStep_eq_splittingIterMatrix_mulVec_add, splittingStep_fixed_iff hsplit]

/-- Increment form of a single-coordinate relaxation step:
`relaxStep H c i x = x + Pi.single i (precondResidual H c x i)`. -/
theorem relaxStep_eq_add_single [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c : ι → R) (i : ι) (x : ι → R) :
    relaxStep H c i x = x + Pi.single i (precondResidual H c x i) := by
  ext l
  by_cases hli : l = i
  · subst hli
    simp [precondResidual_apply, sub_mulVec, one_mulVec]
    abel
  · simp [hli]

/-- Residual recurrence for `precondResidual` under one coordinate relaxation step:
`r̂^{k+1} = r̂^k - r̂_i^k * ((1 - H) *ᵥ e_i)`. -/
theorem precondResidual_relaxStep [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (c : ι → R) (i : ι) (x : ι → R) :
    precondResidual H c (relaxStep H c i x) =
      precondResidual H c x - precondResidual H c x i • ((1 - H) *ᵥ Pi.single i (1 : R)) := by
  have hsingle : Pi.single i (precondResidual H c x i) =
      precondResidual H c x i • Pi.single i (1 : R) := by
    ext l; by_cases hli : l = i <;> simp [hli]
  rw [relaxStep_eq_add_single, hsingle, precondResidual_def, precondResidual_def, mulVec_add,
    mulVec_smul]
  ext l; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Coordinatewise recurrence for `precondResidual` under one relaxation step at `i`. -/
theorem precondResidual_relaxStep_apply [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (c : ι → R) (i l : ι) (x : ι → R) :
    precondResidual H c (relaxStep H c i x) l =
      if l = i then precondResidual H c x i * H i i
      else precondResidual H c x l + precondResidual H c x i * H l i := by
  rw [precondResidual_relaxStep]
  have hcol : ((1 - H) *ᵥ Pi.single i (1 : R)) l = (1 : Matrix ι ι R) l i - H l i := by
    simp [mulVec_single]
  by_cases hli : l = i
  · subst hli
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol, Matrix.one_apply_eq, ↓reduceIte]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol, Matrix.one_apply_ne hli, zero_sub,
      hli, ↓reduceIte]
    ring

/-- Residual recurrence for `vecResidual A b` under one relaxation step of a splitting `(M, N)`. -/
theorem vecResidual_relaxStep [Fintype ι] [DecidableEq ι] [CommRing R] (A H : Matrix ι ι R)
    (b c : ι → R) (i : ι) (x : ι → R) :
    vecResidual A b (relaxStep H c i x) =
      vecResidual A b x - precondResidual H c x i • (A *ᵥ Pi.single i (1 : R)) := by
  have hsingle : Pi.single i (precondResidual H c x i) =
      precondResidual H c x i • Pi.single i (1 : R) := by
    ext l; by_cases hli : l = i <;> simp [hli]
  rw [relaxStep_eq_add_single, hsingle, vecResidual_def, vecResidual_def, mulVec_add, mulVec_smul]
  ext l; simp only [Pi.sub_apply, Pi.add_apply]; ring

end ResidualsAndRelaxStep

/-! ### 2. Algorithm 1: Sequential relaxation and cyclic Gauss–Seidel equivalence -/

section SequentialRelaxation

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

private lemma seqRelaxIter_sweep_invariant [Field K] {A : Matrix ι ι K}
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x₀ : ι → K) :
    ∀ m : ℕ, m ≤ Fintype.card ι →
      let gs := splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀
      let e := monoEquivOfFin ι (rfl : Fintype.card ι = Fintype.card ι)
      ∀ j : Fin (Fintype.card ι),
        seqRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ m (e j) =
          if (j : ℕ) < m then gs (e j) else x₀ (e j) := by
  intro m hm gs e j
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < Fintype.card ι := hm
    have hm_le : m ≤ Fintype.card ι := hm_lt.le
    let im : Fin (Fintype.card ι) := ⟨m, hm_lt⟩
    have hidx : seqRelaxIndex (ι := ι) m = e im := by
      rw [seqRelaxIndex_def]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hm_lt)
    rw [seqRelaxIter_succ, hidx]
    by_cases hj : j = im
    · subst hj
      rw [relaxStep_apply_self]
      have hsplit : A.IsMatrixSplitting (A.diagPart - A.strictLowerNegPart)
          A.strictUpperNegPart := isMatrixSplitting_gaussSeidel hdiag
      have hMgs : (A.diagPart - A.strictLowerNegPart) *ᵥ gs =
          A.strictUpperNegPart *ᵥ x₀ + b := by
        dsimp only [gs]
        rw [splittingStep_def, mulVec_mulVec,
          mul_nonsing_inv _ ((A.diagPart - A.strictLowerNegPart).isUnit_iff_isUnit_det.mp
            hsplit.isUnit), one_mulVec]
      have hrow := congrFun hMgs (e im)
      have hdiagInv : A.diagPart⁻¹ = diagonal (fun i ↦ (A i i)⁻¹) :=
        Matrix.inv_eq_right_inv (by
          rw [diagPart_def, diagonal_mul_diagonal]
          ext r c; rcases eq_or_ne r c with rfl | hrc
          · simp [mul_inv_cancel₀ (hdiag r)]
          · simp [hrc])
      have hsum_lhs : ((A.diagPart - A.strictLowerNegPart) *ᵥ gs) (e im) =
          A (e im) (e im) * gs (e im) +
            ∑ l ∈ Finset.univ.filter (fun l : ι ↦ l < e im), A (e im) l * gs l := by
        rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (e im))]
        have hself : (A.diagPart - A.strictLowerNegPart) (e im) (e im) * gs (e im) =
            A (e im) (e im) * gs (e im) := by simp
        have hoff : ∑ l ∈ Finset.univ.erase (e im),
            (A.diagPart - A.strictLowerNegPart) (e im) l * gs l =
            ∑ l ∈ Finset.univ.filter (fun l : ι ↦ l < e im), A (e im) l * gs l := by
          rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ
            (fun l ↦ if l < e im then A (e im) l * gs l else 0) (Finset.mem_univ (e im))]
          simp only [lt_irrefl, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          by_cases hlt : l < e im <;> simp [(Finset.ne_of_mem_erase hl).symm, hlt]
        rw [hself, hoff]
      have hsum_rhs : (A.strictUpperNegPart *ᵥ x₀ + b) (e im) =
          b (e im) - ∑ l ∈ Finset.univ.filter (fun l : ι ↦ e im < l), A (e im) l * x₀ l := by
        rw [Pi.add_apply, mulVec, dotProduct, Finset.sum_filter]
        have hneg : (∑ l : ι, A.strictUpperNegPart (e im) l * x₀ l) =
            -(∑ l : ι, if e im < l then A (e im) l * x₀ l else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hlt : e im < l <;> simp [hlt]
        rw [hneg]; ring
      have hsum_jac : (A.jacobiIter *ᵥ seqRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ m)
          (e im) =
          -(A (e im) (e im))⁻¹ *
            (∑ l ∈ Finset.univ.filter (fun l : ι ↦ l < e im), A (e im) l * gs l +
              ∑ l ∈ Finset.univ.filter (fun l : ι ↦ e im < l), A (e im) l * x₀ l) := by
        have hdiag0 : A.jacobiIter (e im) (e im) = 0 := jacobiIter_apply_self A (e im)
        rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (e im)),
          hdiag0, zero_mul, zero_add]
        have hsplit_sum :
            (∑ l ∈ Finset.univ.erase (e im), A.jacobiIter (e im) l *
              seqRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ m l) =
            ∑ l ∈ Finset.univ.erase (e im), -(A (e im) (e im))⁻¹ * (A (e im) l *
              if l < e im then gs l else x₀ l) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hne : (e im) ≠ l := (Finset.ne_of_mem_erase hl).symm
          have hyl : seqRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ m l =
              if l < e im then gs l else x₀ l := by
            have he_l := ih hm_le (e.symm l)
            rw [e.apply_symm_apply] at he_l
            have hlt_iff : ((e.symm l : Fin (Fintype.card ι)) : ℕ) < m ↔ l < e im := by
              rw [show m = (im : ℕ) from rfl, ← Fin.lt_def, ← e.lt_iff_lt, e.apply_symm_apply]
            simpa [hlt_iff] using he_l
          rw [jacobiIter_apply_ne A hne, hyl, mul_assoc]
        rw [hsplit_sum, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (e im))]
        simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with hlt | hgt
        · simp [hlt, not_lt_of_gt hlt]
        · simp [hgt, not_lt_of_gt hgt]
      have hc : (A.diagPart⁻¹ *ᵥ b) (e im) = (A (e im) (e im))⁻¹ * b (e im) := by
        rw [hdiagInv, mulVec_diagonal]
      have hcomp : (im : ℕ) < m + 1 := Nat.lt_succ_self m
      simp only [hcomp, ↓reduceIte, hsum_jac, hc]
      have hsolve : A (e im) (e im) * gs (e im) = b (e im) -
          (∑ l ∈ Finset.univ.filter (fun l : ι ↦ l < e im), A (e im) l * gs l +
            ∑ l ∈ Finset.univ.filter (fun l : ι ↦ e im < l), A (e im) l * x₀ l) := by
        rw [hsum_lhs, hsum_rhs] at hrow
        rw [eq_sub_of_add_eq hrow, sub_sub, add_comm (∑ l with e im < l, A (e im) l * x₀ l)]
      have hgs_eq : gs (e im) = (A (e im) (e im))⁻¹ * (A (e im) (e im) * gs (e im)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hdiag (e im)), one_mul]
      rw [hgs_eq, hsolve]; ring
    · have hne : e j ≠ e im := fun h ↦ hj (e.injective h)
      rw [relaxStep_apply_ne _ _ hne, ih hm_le j]
      have hiff : ((j : ℕ) < m + 1) ↔ ((j : ℕ) < m) := by
        have hj_ne : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        omega
      simp only [hiff]

/-- **Cyclic Gauss–Seidel equivalence (single sweep)**: performing `Fintype.card ι` sequential
relaxation steps with Jacobi iteration `H = A.jacobiIter` and `c = A.diagPart⁻¹ *ᵥ b` equals one
step of forward Gauss–Seidel `splittingStep (D - L) U b x₀`. -/
theorem seqRelaxIter_card_eq_gaussSeidelStep [Field K] {A : Matrix ι ι K}
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x₀ : ι → K) :
    seqRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ (Fintype.card ι) =
      splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀ := by
  ext i
  let e := monoEquivOfFin ι (rfl : Fintype.card ι = Fintype.card ι)
  have h := seqRelaxIter_sweep_invariant hdiag b x₀ (Fintype.card ι) le_rfl (e.symm i)
  rw [e.apply_symm_apply] at h
  simpa [(e.symm i).isLt] using h

private lemma seqRelaxIter_add {R : Type*} [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R)
    (m k : ℕ) :
    seqRelaxIter H c x₀ (m * Fintype.card ι + k) =
      seqRelaxIter H c (seqRelaxIter H c x₀ (m * Fintype.card ι)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, seqRelaxIter_succ, seqRelaxIter_succ, ih, seqRelaxIndex_def,
      seqRelaxIndex_def]
    have hmod : (m * Fintype.card ι + k) % Fintype.card ι = k % Fintype.card ι := by
      simp [Nat.add_mod]
    simp_rw [hmod]

/-- **Cyclic Gauss–Seidel equivalence (`m` sweeps)**: `m * Fintype.card ι` sequential relaxations
with `H = A.jacobiIter` and `c = A.diagPart⁻¹ *ᵥ b` equal `m` iterations of forward Gauss–Seidel.
-/
theorem seqRelaxIter_mul_card_eq_iterate_gaussSeidelStep [Field K] {A : Matrix ι ι K}
    (hdiag : ∀ i : ι, A i i ≠ 0) (b x₀ : ι → K) (m : ℕ) :
    seqRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ (m * Fintype.card ι) =
      (splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b)^[m] x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, seqRelaxIter_add, ih, Function.iterate_succ_apply',
      seqRelaxIter_card_eq_gaussSeidelStep hdiag]

end SequentialRelaxation

/-! ### 3. Algorithm 2: Greedy relaxation canonical trajectories -/

section GreedyRelaxation

variable {ι R : Type*} [Fintype ι] [Nonempty ι]

private lemma le_greedyResidualStep [Norm R] [NonUnitalNonAssocRing R]
    (A : Matrix ι ι R) (b : ι → R) (β : ι → ℝ) (x : ι → R) (j : ι) :
    β j * ‖vecResidual A b x j‖ ≤
      β (greedyResidualStep A b β x) * ‖vecResidual A b x (greedyResidualStep A b β x)‖ := by
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ β i * ‖vecResidual A b x i‖))
  rw [greedyResidualStep_def, ← hspec.2]
  exact Finset.le_sup' (fun i ↦ β i * ‖vecResidual A b x i‖) (Finset.mem_univ j)

/-- The canonical sequence `greedyResidualSeq` satisfies both `IsRelaxSeq` and
`IsWeightedResidualGreedy`. -/
theorem isWeightedResidualGreedy_greedyResidualSeq [DecidableEq ι] [Norm R] [Ring R]
    (A H : Matrix ι ι R) (b c : ι → R) (β : ι → ℝ) (x₀ : ι → R) :
    let x := greedyResidualSeq A H b c β x₀
    let idx := fun k ↦ greedyResidualStep A b β (x k)
    IsRelaxSeq H c idx x ∧ IsWeightedResidualGreedy A b β idx x :=
  ⟨fun _ ↦ rfl, fun _ j ↦ le_greedyResidualStep A b β _ j⟩

private lemma le_greedyPrecondStep [DecidableEq ι] [Norm R] [Ring R]
    (H : Matrix ι ι R) (c : ι → R) (β : ι → ℝ) (x : ι → R) (j : ι) :
    β j * ‖precondResidual H c x j‖ ≤
      β (greedyPrecondStep H c β x) * ‖precondResidual H c x (greedyPrecondStep H c β x)‖ := by
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ β i * ‖precondResidual H c x i‖))
  rw [greedyPrecondStep_def, ← hspec.2]
  exact Finset.le_sup' (fun i ↦ β i * ‖precondResidual H c x i‖) (Finset.mem_univ j)

/-- The canonical sequence `greedyPrecondSeq` satisfies both `IsRelaxSeq` and
`IsWeightedPrecondGreedy`. -/
theorem isWeightedPrecondGreedy_greedyPrecondSeq [DecidableEq ι] [Norm R] [Ring R]
    (H : Matrix ι ι R) (c : ι → R) (β : ι → ℝ) (x₀ : ι → R) :
    let x := greedyPrecondSeq H c β x₀
    let idx := fun k ↦ greedyPrecondStep H c β (x k)
    IsRelaxSeq H c idx x ∧ IsWeightedPrecondGreedy H c β idx x :=
  ⟨fun _ ↦ rfl, fun _ j ↦ le_greedyPrecondStep H c β _ j⟩

end GreedyRelaxation

/-! ### 4. Algorithm 3: Randomized relaxation and expectation identities -/

section RandomizedRelaxation

section PMFAndProduct

variable {ι : Type*} [Fintype ι]

/-- The canonical coordinate projections `k ↦ (fun ω ↦ ω k)` on `ℕ → ι` are independent under
`randChoiceMeasure`. -/
theorem iIndepFun_randChoiceMeasure [MeasurableSpace ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    iIndepFun (fun k (ω : ℕ → ι) ↦ ω k) (randChoiceMeasure p hp0 hp1) :=
  iIndepFun_infinitePi (X := fun _ i ↦ i) (fun _ ↦ measurable_id)

/-- Each canonical coordinate projection under `randChoiceMeasure` has law
`(probVecPMF p hp0 hp1).toMeasure`. -/
theorem map_eval_randChoiceMeasure [MeasurableSpace ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (k : ℕ) :
    (randChoiceMeasure p hp0 hp1).map (fun ω : ℕ → ι ↦ ω k) =
      (probVecPMF p hp0 hp1).toMeasure :=
  Measure.infinitePi_map_eval _ k

end PMFAndProduct

section RandIter

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Factorization of `randRelaxIter` through the first `k` choices `Fin k → ι`. -/
theorem randRelaxIter_eq_randRelaxEval {Ω : Type*} [Ring R] (H : Matrix ι ι R) (c : ι → R)
    (ξ : ℕ → Ω → ι) (x₀ : ι → R) (k : ℕ) (ω : Ω) :
    randRelaxIter H c ξ x₀ k ω = randRelaxEval H c x₀ k (fun j : Fin k ↦ ξ j.1 ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [randRelaxIter_succ, randRelaxEval_succ, ih]
    rfl

end RandIter

section RandFiltration

variable {ι Ω : Type*} [MeasurableSpace ι]

private lemma indep_relaxPrefixFiltration {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ℕ → Ω → ι} (hξ : ∀ k, Measurable (ξ k))
    (hIndep : iIndepFun ξ P) (k : ℕ) :
    Indep (relaxPrefixFiltration ξ k) (MeasurableSpace.comap (ξ k) inferInstance) P := by
  have hind := indep_iSup_of_disjoint (m := fun n ↦ MeasurableSpace.comap (ξ n) inferInstance)
    (fun n ↦ (hξ n).comap_le) hIndep (S := Set.Iio k) (T := {k})
    (Set.disjoint_singleton_right.mpr (lt_irrefl k))
  rw [relaxPrefixFiltration_def]
  refine indep_of_indep_of_le hind (iSup_le fun j ↦ ?_) ?_
  · exact le_iSup_of_le (j : ℕ) (le_iSup_of_le j.isLt le_rfl)
  · exact le_iSup_of_le k (le_iSup_of_le rfl le_rfl)

private lemma measurable_prefixTuple (ξ : ℕ → Ω → ι) (k : ℕ) :
    @Measurable Ω (Fin k → ι) (relaxPrefixFiltration ξ k) MeasurableSpace.pi
      (fun ω (j : Fin k) ↦ ξ j.1 ω) := by
  rw [relaxPrefixFiltration_def]
  exact @measurable_pi_iff Ω (Fin k) (fun _ ↦ ι)
      (⨆ j : Fin k, MeasurableSpace.comap (ξ j.1) inferInstance) (fun _ ↦ inferInstance)
      (fun ω j ↦ ξ j.1 ω) |>.mpr fun j ↦
    @Measurable.mono Ω ι (MeasurableSpace.comap (ξ j.1) inferInstance)
      (⨆ t : Fin k, MeasurableSpace.comap (ξ t.1) inferInstance) inferInstance inferInstance
      (ξ j.1) (comap_measurable (ξ j.1))
      (le_iSup (fun t : Fin k ↦ MeasurableSpace.comap (ξ t.1) inferInstance) j) le_rfl

end RandFiltration

section RandExpectations

variable {ι R Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω}

private lemma measurable_comp_randRelaxIter [Ring R] (H : Matrix ι ι R) (c : ι → R)
    (ξ : ℕ → Ω → ι) (x₀ : ι → R) (k : ℕ) (Φ : (ι → R) → ℝ) :
    @Measurable Ω ℝ (relaxPrefixFiltration ξ k) inferInstance
      (fun ω ↦ Φ (randRelaxIter H c ξ x₀ k ω)) := by
  have heq : (fun ω ↦ Φ (randRelaxIter H c ξ x₀ k ω)) =
      (fun v : Fin k → ι ↦ Φ (randRelaxEval H c x₀ k v)) ∘ (fun ω j ↦ ξ j.1 ω) := by
    ext ω; simp [randRelaxIter_eq_randRelaxEval]
  rw [heq]
  exact @Measurable.comp Ω (Fin k → ι) ℝ (relaxPrefixFiltration ξ k) MeasurableSpace.pi
    inferInstance _ _ (measurable_of_finite _) (measurable_prefixTuple ξ k)

private lemma integrable_comp_randRelaxIter [IsFiniteMeasure P]
    [Ring R] (H : Matrix ι ι R) (c : ι → R) {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n))
    (x₀ : ι → R) (k : ℕ) (Φ : (ι → R) → ℝ) :
    Integrable (fun ω ↦ Φ (randRelaxIter H c ξ x₀ k ω)) P := by
  have hm := (measurable_comp_randRelaxIter H c ξ x₀ k Φ).mono
    (relaxPrefixFiltration_le hξ k) le_rfl
  let M : ℝ := ∑ v : Fin k → ι, |Φ (randRelaxEval H c x₀ k v)|
  refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all P fun ω ↦ ?_)
  rw [randRelaxIter_eq_randRelaxEval, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun v _ ↦ abs_nonneg (Φ (randRelaxEval H c x₀ k v)))
    (Finset.mem_univ _)

private lemma setIntegral_randRelaxIter_succ_eq
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) (k : ℕ) (Φ : (ι → R) → ℝ)
    {s : Set Ω} (hs : MeasurableSet[relaxPrefixFiltration ξ k] s) :
    ∫ ω in s, Φ (randRelaxIter H c ξ x₀ (k + 1) ω) ∂P =
      ∫ ω in s, ∑ i : ι, p i * Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) ∂P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hs_m : MeasurableSet s := relaxPrefixFiltration_le hξ k s hs
  have hind := indep_relaxPrefixFiltration hξ hIndep k
  have hpart : (fun ω ↦ Φ (randRelaxIter H c ξ x₀ (k + 1) ω)) =
      fun ω ↦ ∑ i : ι, Set.indicator ((ξ k) ⁻¹' {i}) (fun _ ↦ (1 : ℝ)) ω *
        Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) := by
    ext ω
    rw [randRelaxIter_succ, Finset.sum_eq_single (ξ k ω)]
    · simp [Set.indicator_of_mem]
    · intro i _ hi
      simp [Set.indicator_of_notMem, hi.symm]
    · intro hmem; exact absurd (Finset.mem_univ (ξ k ω)) hmem
  have hint_term : ∀ i : ι,
      IntegrableOn (fun ω ↦ Set.indicator ((ξ k) ⁻¹' {i}) (fun _ ↦ (1 : ℝ)) ω *
        Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω))) s P := fun i ↦ by
    have hbd := integrable_comp_randRelaxIter (P := P) H c hξ x₀ k
      (fun y ↦ Φ (relaxStep H c i y))
    have heq_ind : (fun ω ↦ Set.indicator ((ξ k) ⁻¹' {i}) (fun _ ↦ (1 : ℝ)) ω *
          Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω))) =
        Set.indicator ((ξ k) ⁻¹' {i})
          (fun ω ↦ Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω))) := by
      ext ω; by_cases hω : ξ k ω = i <;> simp [Set.indicator, hω]
    rw [heq_ind]
    exact (hbd.indicator ((hξ k) (measurableSet_singleton i))).integrableOn
  have hterm : ∀ i : ι,
      ∫ ω in s, Set.indicator ((ξ k) ⁻¹' {i}) (fun _ ↦ (1 : ℝ)) ω *
        Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) ∂P =
      ∫ ω in s, p i * Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) ∂P := fun i ↦ by
    let ind_i : Ω → ℝ := Set.indicator ((ξ k) ⁻¹' {i}) (fun _ ↦ (1 : ℝ))
    let f_i : Ω → ℝ := fun ω ↦ Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω))
    have h_const_m : @Measurable Ω ℝ (MeasurableSpace.comap (ξ k) inferInstance) inferInstance
        (fun _ ↦ (1 : ℝ)) :=
      @measurable_const ℝ Ω inferInstance (MeasurableSpace.comap (ξ k) inferInstance) 1
    have h_ind_m : @Measurable Ω ℝ (MeasurableSpace.comap (ξ k) inferInstance) inferInstance
        ind_i :=
      h_const_m.indicator ⟨{i}, measurableSet_singleton i, rfl⟩
    have hf_m : @Measurable Ω ℝ (relaxPrefixFiltration ξ k) inferInstance f_i :=
      measurable_comp_randRelaxIter H c ξ x₀ k (fun y ↦ Φ (relaxStep H c i y))
    have hsf_m : @Measurable Ω ℝ (relaxPrefixFiltration ξ k) inferInstance (s.indicator f_i) :=
      hf_m.indicator hs
    have hInd_pair : IndepFun ind_i (s.indicator f_i) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind.symm h_ind_m.comap_le hsf_m.comap_le
    have h_ind_ae : AEStronglyMeasurable ind_i P :=
      (h_ind_m.mono (hξ k).comap_le le_rfl).aestronglyMeasurable
    have hsf_ae : AEStronglyMeasurable (s.indicator f_i) P :=
      (hsf_m.mono (relaxPrefixFiltration_le hξ k) le_rfl).aestronglyMeasurable
    have hind_int : ∫ ω, ind_i ω ∂P = p i := by
      have hmeas_pre : MeasurableSet ((ξ k) ⁻¹' {i}) := (hξ k) (measurableSet_singleton i)
      have h_eq : ind_i = ((ξ k) ⁻¹' {i}).indicator (1 : Ω → ℝ) := rfl
      rw [h_eq, integral_indicator_one hmeas_pre, measureReal_def,
        ← Measure.map_apply (hξ k) (measurableSet_singleton i), hLaw k,
        PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
        toReal_probVecPMF_apply]
    calc ∫ ω in s, ind_i ω * f_i ω ∂P
        = ∫ ω, ind_i ω * s.indicator f_i ω ∂P := by
          rw [← integral_indicator hs_m]
          congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [hω]
      _ = (∫ ω, ind_i ω ∂P) * (∫ ω, s.indicator f_i ω ∂P) :=
          hInd_pair.integral_fun_mul_eq_mul_integral h_ind_ae hsf_ae
      _ = p i * ∫ ω in s, f_i ω ∂P := by rw [hind_int, integral_indicator hs_m]
      _ = ∫ ω in s, p i * f_i ω ∂P := (integral_const_mul _ _).symm
  rw [hpart, integral_finsetSum Finset.univ (fun i _ ↦ hint_term i)]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦
    ((integrable_comp_randRelaxIter H c hξ x₀ k (fun y ↦ Φ (relaxStep H c i y))).const_mul
      (p i)).integrableOn)]

/-- **Conditional expectation identity for randomized relaxation**:
`P[Φ(X_{k+1}) | ℱ_k] =ᵐ[P] ∑ i, p_i * Φ(relaxStep H c i (X_k))`. -/
theorem condExp_randRelaxIter_eq
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) (k : ℕ) (Φ : (ι → R) → ℝ) :
    P[fun ω ↦ Φ (randRelaxIter H c ξ x₀ (k + 1) ω) | relaxPrefixFiltration ξ k] =ᵐ[P]
      fun ω ↦ ∑ i : ι, p i * Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hm := relaxPrefixFiltration_le hξ k
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    (integrable_comp_randRelaxIter H c hξ x₀ (k + 1) Φ)
    (fun s _ _ ↦ (integrable_comp_randRelaxIter H c hξ x₀ k
      (fun y ↦ ∑ i : ι, p i * Φ (relaxStep H c i y))).integrableOn)
    (fun s hs _ ↦ (setIntegral_randRelaxIter_succ_eq hp0 hp1 hξ hIndep hLaw H c x₀ k Φ hs).symm)
    ((measurable_comp_randRelaxIter H c ξ x₀ k
      (fun y ↦ ∑ i : ι, p i * Φ (relaxStep H c i y))).stronglyMeasurable).aestronglyMeasurable
    ).symm

/-- **Unconditional one-step expectation identity for randomized relaxation**:
`𝔼[Φ(X_{k+1})] = ∑ i, p_i * 𝔼[Φ(relaxStep H c i (X_k))]`. -/
theorem integral_randRelaxIter_succ_eq
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) (k : ℕ) (Φ : (ι → R) → ℝ) :
    ∫ ω, Φ (randRelaxIter H c ξ x₀ (k + 1) ω) ∂P =
      ∑ i : ι, p i * ∫ ω, Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) ∂P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have h := setIntegral_randRelaxIter_succ_eq hp0 hp1 hξ hIndep hLaw H c x₀ k Φ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [h, integral_finsetSum Finset.univ (fun i _ ↦
    (integrable_comp_randRelaxIter H c hξ x₀ k (fun y ↦ Φ (relaxStep H c i y))).const_mul (p i))]
  refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- **Iterated expectation contraction for randomized relaxation**: if `0 ≤ q` and
`∑ i, p_i * Φ(relaxStep H c i x) ≤ q * Φ(x)` pointwise, then
`𝔼[Φ(X_k)] ≤ q ^ k * Φ(x₀)`. -/
theorem integral_randRelaxIter_le_pow
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) (Φ : (ι → R) → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ x : ι → R, ∑ i : ι, p i * Φ (relaxStep H c i x) ≤ q * Φ x) (k : ℕ) :
    ∫ ω, Φ (randRelaxIter H c ξ x₀ k ω) ∂P ≤ q ^ k * Φ x₀ := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc := setIntegral_randRelaxIter_succ_eq hp0 hp1 hξ hIndep hLaw H c x₀ k Φ
      MeasurableSet.univ
    simp only [Measure.restrict_univ] at hsucc
    have hle1 : ∫ ω, ∑ i : ι, p i * Φ (relaxStep H c i (randRelaxIter H c ξ x₀ k ω)) ∂P ≤
        ∫ ω, q * Φ (randRelaxIter H c ξ x₀ k ω) ∂P :=
      integral_mono
        (integrable_comp_randRelaxIter H c hξ x₀ k
          (fun y ↦ ∑ i : ι, p i * Φ (relaxStep H c i y)))
        ((integrable_comp_randRelaxIter H c hξ x₀ k Φ).const_mul q)
        (fun ω ↦ hstep _)
    rw [hsucc]
    refine hle1.trans ?_
    rw [integral_const_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hq

end RandExpectations

end RandomizedRelaxation

/-! ### 5. Kaczmarz row-projection identity -/

section KaczmarzProjection

/-- Over `RCLike 𝕜`, if row `A i` is nonzero, one `kaczmarzRelaxStep` satisfies the `i`-th
equation `(A *ᵥ kaczmarzRelaxStep A b i x) i = b i`. -/
theorem mulVec_kaczmarzRelaxStep_apply_self {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {i : ι} (hrow : A i ≠ 0) (b x : ι → 𝕜) :
    (A *ᵥ kaczmarzRelaxStep A b i x) i = b i := by
  have hre : 0 < ∑ j : ι, ‖A i j‖ ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hrow
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj₀)⟩
  have hden_eq : A i ⬝ᵥ star (A i) = ((∑ j : ι, ‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.mul_conj, map_sum,
      ← RCLike.ofReal_pow]
  have hden_ne : A i ⬝ᵥ star (A i) ≠ 0 := by
    rw [hden_eq]
    exact_mod_cast hre.ne'
  rw [mulVec, kaczmarzRelaxStep_def, dotProduct_add, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hden_ne, add_sub_cancel]

end KaczmarzProjection

end Papers.arxiv_2209_03757
