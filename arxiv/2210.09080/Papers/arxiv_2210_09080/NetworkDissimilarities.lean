module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2210_09080.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Signed Network Dissimilarities, Decompositions, and DeltaCon Spectral Bounds

This module formalizes Chapter 8 (`network_comparison/{definitions,dissimilarity,methods,lemmas}`)
of `arXiv:2210.09080v1`: network skeletons, Jordan positive/negative decompositions, block direct
sums, benchmark attack operators (shift, magnitude swap, sign flip), entrywise `L_1` relative and
normalized errors, mixed-sign sparsity-adjusted Spearman correlation and its subconvex
decomposition, unweighted and weighted mixed-sign Jaccard similarities with FDR/FMR rates, and
mixed-sign DeltaCon distance with sharp Neumann-series convergence bounds.

## Main declarations

* `Papers.«arxiv-2210.09080».networkDirectSum`, `Papers.«arxiv-2210.09080».shiftAttack`,
  `Papers.«arxiv-2210.09080».magnitudeSwapAttack`, `Papers.«arxiv-2210.09080».signFlipAttack`
* `Papers.«arxiv-2210.09080».entrywiseL1Norm`, `Papers.«arxiv-2210.09080».relativeL1Error`,
  `Papers.«arxiv-2210.09080».normalizedL1Error`,
  `Papers.«arxiv-2210.09080».entrywiseL1Norm_sub_eq_add_pos_neg`,
  `Papers.«arxiv-2210.09080».relativeL1Error_convex_combination`
* `Papers.«arxiv-2210.09080».projection_lemma`, `Papers.«arxiv-2210.09080».tieAvgRank`,
  `Papers.«arxiv-2210.09080».sum_tieAvgRank`, `Papers.«arxiv-2210.09080».centeredDot_sumElim_add`,
  `Papers.«arxiv-2210.09080».subconvex_sqrt_coeffs_le_one`,
  `Papers.«arxiv-2210.09080».mixedSignSpearman`,
  `Papers.«arxiv-2210.09080».mixedSignSpearman_subconvex_decomposition`
* `Papers.«arxiv-2210.09080».unsignedJaccard`, `Papers.«arxiv-2210.09080».mixedSignJaccard`,
  `Papers.«arxiv-2210.09080».weightedUnsignedJaccard`,
  `Papers.«arxiv-2210.09080».weightedMixedSignJaccard`, `Papers.«arxiv-2210.09080».mixedSignFDR`,
  `Papers.«arxiv-2210.09080».mixedSignFMR`
* `Papers.«arxiv-2210.09080».deltaConW`, `Papers.«arxiv-2210.09080».deltaConSim`,
  `Papers.«arxiv-2210.09080».deltaConDefaultEps`, `Papers.«arxiv-2210.09080».signedMatusitaDist`,
  `Papers.«arxiv-2210.09080».mixedSignDeltaCon`,
  `Papers.«arxiv-2210.09080».deltacon_neumann_converges`,
  `Papers.«arxiv-2210.09080».deltacon_neg_eps_counterexample`,
  `Papers.«arxiv-2210.09080».deltacon_sharp_neg`, `Papers.«arxiv-2210.09080».deltacon_sharp_pos`

## Formalization notes

In `network_comparison/lemmas.tex:191–194` (`\label{lem:deltacon}`) of `arXiv:2210.09080v1`,
`\varepsilon < (1 + \|\mathbf{A}\|_\infty)^{-1}` omits `0 \le \varepsilon` (`:212–215` pulls
`\varepsilon` out of an absolute value). `deltacon_neg_eps_counterexample` refutes `\varepsilon < 0`
at `\varepsilon = -1 / 3` on `Fin 2`, and `deltacon_neumann_converges` proves `0 ≤ eps`.
-/

public section

namespace Papers.arxiv_2210_09080

open Filter Topology
open scoped ENNReal Matrix NNReal

noncomputable section

private lemma div_eq_coeff_mul_div {a b d : ℝ} (h0 : b = 0 → a = 0) :
    a / d = (b / d) * (a / b) := by
  by_cases hb : b = 0 <;> [simp [hb, h0 hb]; rw [mul_comm, div_mul_div_cancel₀ hb]]

/-! ### Skeletons, Jordan Decomposition, Direct Sum, and Benchmark Attacks -/

section SkeletonJordan
variable {ι : Type*}

/-- On non-negative networks, signed and unsigned skeletons coincide (`definitions.tex:80`). -/
theorem signedSkeleton_eq_unsignedSkeleton_of_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : signedSkeleton A = unsignedSkeleton A := by
  ext i j; rcases (hA i j).eq_or_lt with h0 | hpos <;>
    [simp [← h0]; simp [realSign_of_pos hpos, hpos.ne']]

/-- On non-negative networks, the magnitude skeleton equals the matrix (`definitions.tex:97`). -/
theorem magnitudeSkeleton_eq_self_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    magnitudeSkeleton A = A := by ext i j; simp [abs_of_nonneg (hA i j)]

/-- `ℳ(𝒮^±(A)) = 𝒮(A)` (`network_comparison/definitions.tex:97`). -/
@[simp]
theorem magnitudeSkeleton_signedSkeleton (A : Matrix ι ι ℝ) :
    magnitudeSkeleton (signedSkeleton A) = unsignedSkeleton A := by ext i j; simp
theorem posPartMatrix_nonneg (A : Matrix ι ι ℝ) (i j : ι) : 0 ≤ posPartMatrix A i j := by simp
theorem negPartMatrix_nonneg (A : Matrix ι ι ℝ) (i j : ι) : 0 ≤ negPartMatrix A i j := by simp

/-- Jordan decomposition `A⁺ - A⁻ = A` (`network_comparison/definitions.tex:104`). -/
@[simp]
theorem posPartMatrix_sub_negPartMatrix (A : Matrix ι ι ℝ) :
    posPartMatrix A - negPartMatrix A = A := by
  ext i j; simp only [Matrix.sub_apply, posPartMatrix_apply, negPartMatrix_apply]
  rcases le_total 0 (A i j) with h | h <;>
    [rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)];
     rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]] <;> ring

/-- Sum of Jordan parts `A⁺ + A⁻ = ℳ(A)` (`network_comparison/definitions.tex:104`). -/
@[simp]
theorem posPartMatrix_add_negPartMatrix (A : Matrix ι ι ℝ) :
    posPartMatrix A + negPartMatrix A = magnitudeSkeleton A := by
  ext i j
  simp only [Matrix.add_apply, posPartMatrix_apply, negPartMatrix_apply, magnitudeSkeleton_apply]
  rcases le_total 0 (A i j) with h | h <;>
    [rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h];
     rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]] <;> ring

/-- Entrywise orthogonality `(A⁺)_{ij} (A⁻)_{ij} = 0` (`network_comparison/definitions.tex:104`). -/
theorem posPartMatrix_mul_negPartMatrix_apply (A : Matrix ι ι ℝ) (i j : ι) :
    posPartMatrix A i j * negPartMatrix A i j = 0 := by
  simp only [posPartMatrix_apply, negPartMatrix_apply]
  rcases le_total 0 (A i j) with h | h <;> [simp [max_eq_right (neg_nonpos.mpr h)]; simp [h]]

@[simp]
theorem posPartMatrix_signedSkeleton (A : Matrix ι ι ℝ) :
    posPartMatrix (signedSkeleton A) = unsignedSkeleton (posPartMatrix A) := by
  ext i j; simp only [posPartMatrix_apply, signedSkeleton_apply, unsignedSkeleton_apply]
  rcases lt_trichotomy (A i j) 0 with h | h | h
  · simp [realSign_of_neg h, max_eq_right h.le]
  · simp [h]
  · simp [realSign_of_pos h, max_eq_left h.le, h.ne']
@[simp]
theorem negPartMatrix_signedSkeleton (A : Matrix ι ι ℝ) :
    negPartMatrix (signedSkeleton A) = unsignedSkeleton (negPartMatrix A) := by
  ext i j; simp only [negPartMatrix_apply, signedSkeleton_apply, unsignedSkeleton_apply]
  rcases lt_trichotomy (A i j) 0 with h | h | h
  · have hpos : 0 < -A i j := neg_pos.mpr h
    simp [realSign_of_neg h, max_eq_left hpos.le, hpos.ne']
  · simp [h]
  · simp [realSign_of_pos h, max_eq_right (neg_nonpos.mpr h.le)]

/-- Constant shift by `c` on nonzero edges (`network_comparison/methods.tex:34`). -/
def edgeShift (c : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if A i j = 0 then 0 else A i j + c
theorem edgeShift_def (c : ℝ) (A : Matrix ι ι ℝ) :
    edgeShift c A = Matrix.of fun i j ↦ if A i j = 0 then 0 else A i j + c := (rfl)
@[simp]
theorem edgeShift_apply (c : ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    edgeShift c A i j = if A i j = 0 then 0 else A i j + c := (rfl)
end SkeletonJordan

section EdgeSetsAndAttacks
variable {ι : Type*} [Fintype ι]
@[simp]
theorem edgeSupport_unsignedSkeleton (A : Matrix ι ι ℝ) :
    edgeSupport (unsignedSkeleton A) = edgeSupport A := by ext e; simp
@[simp]
theorem edgeSupport_signedSkeleton (A : Matrix ι ι ℝ) :
    edgeSupport (signedSkeleton A) = edgeSupport A := by ext e; simp
@[simp]
theorem edgeSupport_magnitudeSkeleton (A : Matrix ι ι ℝ) :
    edgeSupport (magnitudeSkeleton A) = edgeSupport A := by ext e; simp
theorem mem_edgeSupport_posPartMatrix {A : Matrix ι ι ℝ} {e : ι × ι} :
    e ∈ edgeSupport (posPartMatrix A) ↔ 0 < A e.1 e.2 := by simp [posPartMatrix_apply, not_le]

theorem mem_edgeSupport_negPartMatrix {A : Matrix ι ι ℝ} {e : ι × ι} :
    e ∈ edgeSupport (negPartMatrix A) ↔ A e.1 e.2 < 0 := by simp [negPartMatrix_apply, not_le]

theorem disjoint_edgeSupport_pos_neg (A : Matrix ι ι ℝ) :
    Disjoint (edgeSupport (posPartMatrix A)) (edgeSupport (negPartMatrix A)) :=
  Finset.disjoint_left.mpr fun _ hp hn ↦
    (lt_asymm (mem_edgeSupport_posPartMatrix.mp hp) (mem_edgeSupport_negPartMatrix.mp hn)).elim

theorem card_edgeSupport_eq_add_pos_neg (A : Matrix ι ι ℝ) :
    (edgeSupport A).card =
      (edgeSupport (posPartMatrix A)).card + (edgeSupport (negPartMatrix A)).card := by
  classical
  have hunion : edgeSupport (posPartMatrix A) ∪ edgeSupport (negPartMatrix A) = edgeSupport A := by
    ext e; rw [Finset.mem_union, mem_edgeSupport_posPartMatrix, mem_edgeSupport_negPartMatrix,
      mem_edgeSupport]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [← hunion, Finset.card_union_of_disjoint (disjoint_edgeSupport_pos_neg A)]

/-- Positive edges are at least as numerous as negative edges (`methods.tex:22`). -/
abbrev isPosPredominant (A : Matrix ι ι ℝ) : Prop :=
  (edgeSupport (negPartMatrix A)).card ≤ (edgeSupport (posPartMatrix A)).card

/-- Sign-flip attack negating all edges of the predominant sign (`methods.tex:41`). -/
def signFlipAttack (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if isPosPredominant A then (if 0 < A i j then -A i j else A i j)
    else (if A i j < 0 then -A i j else A i j)
theorem signFlipAttack_def (A : Matrix ι ι ℝ) :
    signFlipAttack A = Matrix.of fun i j ↦
      if isPosPredominant A then (if 0 < A i j then -A i j else A i j)
      else (if A i j < 0 then -A i j else A i j) := (rfl)

/-- The sign-flip attack preserves all edge magnitudes (`methods.tex:43`). -/
@[simp]
theorem magnitudeSkeleton_signFlipAttack (A : Matrix ι ι ℝ) :
    magnitudeSkeleton (signFlipAttack A) = magnitudeSkeleton A := by
  ext i j; simp only [magnitudeSkeleton_apply, signFlipAttack_def, Matrix.of_apply]
  split_ifs <;> simp [abs_neg]
theorem signFlipAttack_eq_neg_magnitudeSkeleton {A : Matrix ι ι ℝ} (h : isPosPredominant A) :
    signFlipAttack A = -magnitudeSkeleton A := by
  ext i j; simp only [signFlipAttack_def, Matrix.of_apply, h, ↓reduceIte, Matrix.neg_apply,
    magnitudeSkeleton_apply]
  rcases lt_trichotomy (A i j) 0 with hlt | h0 | hgt
  · simp [not_lt.mpr hlt.le, abs_of_neg hlt]
  · simp [h0]
  · simp [hgt, abs_of_pos hgt]
theorem signFlipAttack_eq_magnitudeSkeleton {A : Matrix ι ι ℝ} (h : ¬ isPosPredominant A) :
    signFlipAttack A = magnitudeSkeleton A := by
  ext i j; simp only [signFlipAttack_def, Matrix.of_apply, h, ↓reduceIte, magnitudeSkeleton_apply]
  rcases lt_trichotomy (A i j) 0 with hlt | h0 | hgt
  · simp [hlt, abs_of_neg hlt]
  · simp [h0]
  · simp [not_lt.mpr hgt.le, abs_of_pos hgt]

/-- Monotone enumeration of `edgeSupport A` sorted by `|A e.1 e.2|` (`methods.tex:38`). -/
def activeEdgeMagEquiv (A : Matrix ι ι ℝ) : Fin (edgeSupport A).card ≃ edgeSupport A :=
  let e₀ : Fin (edgeSupport A).card ≃ edgeSupport A := (edgeSupport A).equivFin.symm
  (Tuple.sort (fun k ↦ |A (e₀ k).1.1 (e₀ k).1.2|)).trans e₀

/-- Magnitude-swap attack reversing sorted active-edge magnitudes (`methods.tex:36`). -/
def magnitudeSwapAttack (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let σ := activeEdgeMagEquiv A
  Matrix.of fun i j ↦
    if h : A i j ≠ 0 then
      let k := Fin.rev (σ.symm ⟨(i, j), mem_edgeSupport.mpr h⟩)
      realSign (A i j) * |A (σ k).1.1 (σ k).1.2|
    else 0
theorem magnitudeSwapAttack_def (A : Matrix ι ι ℝ) :
    magnitudeSwapAttack A = Matrix.of fun i j ↦
      if h : A i j ≠ 0 then
        let k := Fin.rev ((activeEdgeMagEquiv A).symm ⟨(i, j), mem_edgeSupport.mpr h⟩)
        realSign (A i j) * |A ((activeEdgeMagEquiv A) k).1.1 ((activeEdgeMagEquiv A) k).1.2|
      else 0 := (rfl)

/-- The magnitude-swap attack preserves the signed skeleton (`methods.tex:38`). -/
@[simp]
theorem signedSkeleton_magnitudeSwapAttack (A : Matrix ι ι ℝ) :
    signedSkeleton (magnitudeSwapAttack A) = signedSkeleton A := by
  ext i j; rw [signedSkeleton_apply, signedSkeleton_apply, magnitudeSwapAttack_def, Matrix.of_apply]
  split_ifs with h
  · set e' := activeEdgeMagEquiv A (Fin.rev ((activeEdgeMagEquiv A).symm
      ⟨(i, j), mem_edgeSupport.mpr h⟩))
    have he' : 0 < |A e'.1.1 e'.1.2| := abs_pos.mpr (mem_edgeSupport.mp e'.2)
    rcases lt_or_gt_of_ne h with hlt | hgt <;>
      [rw [realSign_of_neg hlt, neg_one_mul, realSign_neg, realSign_of_pos he'];
       rw [realSign_of_pos hgt, one_mul, realSign_of_pos he']]
  · push Not at h; rw [h]
@[simp]
theorem edgeSupport_magnitudeSwapAttack (A : Matrix ι ι ℝ) :
    edgeSupport (magnitudeSwapAttack A) = edgeSupport A := by
  rw [← edgeSupport_signedSkeleton (magnitudeSwapAttack A), signedSkeleton_magnitudeSwapAttack,
    edgeSupport_signedSkeleton]

/-- `magnitudeSwapAttack A` reverses sorted active-edge magnitudes (`methods.tex:39`). -/
theorem magnitudeSwapAttack_reverses_sorted_magnitudes (A : Matrix ι ι ℝ) :
    Monotone (fun k ↦ |A (activeEdgeMagEquiv A k).1.1 (activeEdgeMagEquiv A k).1.2|) ∧
      ∀ k, |magnitudeSwapAttack A (activeEdgeMagEquiv A k).1.1 (activeEdgeMagEquiv A k).1.2| =
        |A (activeEdgeMagEquiv A (Fin.rev k)).1.1 (activeEdgeMagEquiv A (Fin.rev k)).1.2| := by
  refine ⟨Tuple.monotone_sort (fun k ↦
    |A ((edgeSupport A).equivFin.symm k).1.1 ((edgeSupport A).equivFin.symm k).1.2|), fun k ↦ ?_⟩
  set σ := activeEdgeMagEquiv A
  have hne : A (σ k).1.1 (σ k).1.2 ≠ 0 := mem_edgeSupport.mp (σ k).2
  have hsub : (⟨((σ k).1.1, (σ k).1.2), mem_edgeSupport.mpr hne⟩ : edgeSupport A) = σ k := by
    ext <;> rfl
  rw [magnitudeSwapAttack_def, Matrix.of_apply]; split_ifs
  simp only [abs_mul, abs_realSign, hne, ↓reduceIte, one_mul, abs_abs, hsub]
  rw [show activeEdgeMagEquiv A = σ from rfl, σ.symm_apply_apply]

section ShiftAttackNonempty
variable [Nonempty ι]
/-- Shift attack forcing all active edges to the non-predominant sign (`methods.tex:31`). -/
def shiftAttack (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if isPosPredominant A then
    edgeShift (-(2 * Finset.univ.sup' Finset.univ_nonempty fun e : ι × ι ↦ A e.1 e.2)) A
  else
    edgeShift (2 * |Finset.univ.inf' Finset.univ_nonempty fun e : ι × ι ↦ A e.1 e.2|) A
theorem shiftAttack_def (A : Matrix ι ι ℝ) :
    shiftAttack A =
      if isPosPredominant A then
        edgeShift (-(2 * Finset.univ.sup' Finset.univ_nonempty fun e : ι × ι ↦ A e.1 e.2)) A
      else
        edgeShift (2 * |Finset.univ.inf' Finset.univ_nonempty fun e : ι × ι ↦ A e.1 e.2|) A :=
  (rfl)

/-- When positive edges predominate and a positive edge exists, `shiftAttack A` forces active edges
negative, matches `signFlipAttack A` on signs, and preserves edge order (`methods.tex:34`). -/
theorem shiftAttack_of_posPredominant {A : Matrix ι ι ℝ} (hpred : isPosPredominant A)
    (hpos : ∃ i j, 0 < A i j) :
    (∀ e ∈ edgeSupport A, shiftAttack A e.1 e.2 < 0) ∧
      signedSkeleton (shiftAttack A) = signedSkeleton (signFlipAttack A) ∧
      ∀ e₁ ∈ edgeSupport A, ∀ e₂ ∈ edgeSupport A,
        (shiftAttack A e₁.1 e₁.2 < shiftAttack A e₂.1 e₂.2 ↔ A e₁.1 e₁.2 < A e₂.1 e₂.2) := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun e : ι × ι ↦ A e.1 e.2
  rcases hpos with ⟨i₀, j₀, hi₀⟩
  have hMpos : 0 < M := hi₀.trans_le
    (Finset.le_sup' (fun e : ι × ι ↦ A e.1 e.2) (Finset.mem_univ (i₀, j₀)))
  have hneg : ∀ e ∈ edgeSupport A, shiftAttack A e.1 e.2 < 0 := fun e he ↦ by
    have hle : A e.1 e.2 ≤ M := Finset.le_sup' (fun p : ι × ι ↦ A p.1 p.2) (Finset.mem_univ e)
    simp only [shiftAttack_def, hpred, ↓reduceIte, edgeShift_apply, mem_edgeSupport.mp he]; linarith
  refine ⟨hneg, ?_, fun _ he₁ _ he₂ ↦ ?_⟩
  · ext i j; rw [signFlipAttack_eq_neg_magnitudeSkeleton hpred]
    by_cases hij : A i j = 0 <;> [simp [shiftAttack_def, hpred, hij];
      simp [realSign_of_neg (hneg (i, j) (mem_edgeSupport.mpr hij)),
        realSign_of_pos (abs_pos.mpr hij)]]
  · simp [shiftAttack_def, hpred, mem_edgeSupport.mp he₁, mem_edgeSupport.mp he₂]

/-- When negative edges strictly predominate, `shiftAttack A` forces active edges positive,
matches `signFlipAttack A` on signs, and preserves edge order (`methods.tex:34`). -/
theorem shiftAttack_of_negPredominant {A : Matrix ι ι ℝ} (hpred : ¬ isPosPredominant A) :
    (∀ e ∈ edgeSupport A, 0 < shiftAttack A e.1 e.2) ∧
      signedSkeleton (shiftAttack A) = signedSkeleton (signFlipAttack A) ∧
      ∀ e₁ ∈ edgeSupport A, ∀ e₂ ∈ edgeSupport A,
        (shiftAttack A e₁.1 e₁.2 < shiftAttack A e₂.1 e₂.2 ↔ A e₁.1 e₁.2 < A e₂.1 e₂.2) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (not_le.mp hpred))
  set m := Finset.univ.inf' Finset.univ_nonempty fun e : ι × ι ↦ A e.1 e.2
  have hmlt : m < 0 := (Finset.inf'_le (fun e : ι × ι ↦ A e.1 e.2) (Finset.mem_univ e₀)).trans_lt
    (mem_edgeSupport_negPartMatrix.mp he₀)
  have hpos : ∀ e ∈ edgeSupport A, 0 < shiftAttack A e.1 e.2 := fun e he ↦ by
    have hge : m ≤ A e.1 e.2 := Finset.inf'_le (fun p : ι × ι ↦ A p.1 p.2) (Finset.mem_univ e)
    simp only [shiftAttack_def, hpred, ↓reduceIte, edgeShift_apply, mem_edgeSupport.mp he]
    rw [abs_of_neg hmlt]; linarith
  refine ⟨hpos, ?_, fun _ he₁ _ he₂ ↦ ?_⟩
  · ext i j; rw [signFlipAttack_eq_magnitudeSkeleton hpred]
    by_cases hij : A i j = 0 <;> [simp [shiftAttack_def, hpred, hij];
      simp [realSign_of_pos (hpos (i, j) (mem_edgeSupport.mpr hij)),
        realSign_of_pos (abs_pos.mpr hij)]]
  · simp [shiftAttack_def, hpred, mem_edgeSupport.mp he₁, mem_edgeSupport.mp he₂]
end ShiftAttackNonempty
end EdgeSetsAndAttacks

section DirectSum
/-- Disjoint union `A₁ ⊕ A₂ = Matrix.fromBlocks A₁ 0 0 A₂` (`definitions.tex:132`). -/
def networkDirectSum {ι₁ ι₂ : Type*} (A₁ : Matrix ι₁ ι₁ ℝ) (A₂ : Matrix ι₂ ι₂ ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks A₁ 0 0 A₂
theorem networkDirectSum_def {ι₁ ι₂ : Type*} (A₁ : Matrix ι₁ ι₁ ℝ) (A₂ : Matrix ι₂ ι₂ ℝ) :
    networkDirectSum A₁ A₂ = Matrix.fromBlocks A₁ 0 0 A₂ := (rfl)

/-- Active edge count of `networkDirectSum A₁ A₂` equals the sum (`definitions.tex:136`). -/
theorem card_edgeSupport_networkDirectSum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁ : Matrix ι₁ ι₁ ℝ) (A₂ : Matrix ι₂ ι₂ ℝ) :
    (edgeSupport (networkDirectSum A₁ A₂)).card =
      (edgeSupport A₁).card + (edgeSupport A₂).card := by
  simp only [networkDirectSum_def, edgeSupport_def, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, ne_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
    not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, zero_add, ite_not]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    (split_ifs with h <;> simp [h])
end DirectSum

/-! ### Entrywise `L_1` Norm, Relative Error, and Normalized Error -/

section EntrywiseL1
variable {ι : Type*} [Fintype ι]
/-- Entrywise `L_1` norm `‖A‖_{[1]} = ∑ i, ∑ j, |A i j|` (`dissimilarity.tex:18`). -/
def entrywiseL1Norm (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, |A i j|
theorem entrywiseL1Norm_def (A : Matrix ι ι ℝ) : entrywiseL1Norm A = ∑ i, ∑ j, |A i j| := (rfl)
@[simp, grind =]
theorem entrywiseL1Norm_zero : entrywiseL1Norm (0 : Matrix ι ι ℝ) = 0 := by simp [entrywiseL1Norm]
theorem entrywiseL1Norm_nonneg (A : Matrix ι ι ℝ) : 0 ≤ entrywiseL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem entrywiseL1Norm_eq_zero_iff {A : Matrix ι ι ℝ} : entrywiseL1Norm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ entrywiseL1Norm_zero⟩
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h i (Finset.mem_univ i)
  exact abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j (Finset.mem_univ j))
theorem entrywiseL1Norm_pos_iff {A : Matrix ι ι ℝ} : 0 < entrywiseL1Norm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, entrywiseL1Norm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨entrywiseL1Norm_nonneg A, h⟩⟩
@[simp]
theorem entrywiseL1Norm_neg (A : Matrix ι ι ℝ) : entrywiseL1Norm (-A) = entrywiseL1Norm A := by
  simp [entrywiseL1Norm]
theorem entrywiseL1Norm_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    entrywiseL1Norm (c • A) = |c| * entrywiseL1Norm A := by
  simp only [entrywiseL1Norm, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
theorem entrywiseL1Norm_add_le (A B : Matrix ι ι ℝ) :
    entrywiseL1Norm (A + B) ≤ entrywiseL1Norm A + entrywiseL1Norm B := by
  simp only [entrywiseL1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
theorem entrywiseL1Norm_sub_comm (A B : Matrix ι ι ℝ) :
    entrywiseL1Norm (A - B) = entrywiseL1Norm (B - A) := by
  rw [← entrywiseL1Norm_neg (A - B), neg_sub]
@[simp]
theorem entrywiseL1Norm_magnitudeSkeleton (A : Matrix ι ι ℝ) :
    entrywiseL1Norm (magnitudeSkeleton A) = entrywiseL1Norm A := by simp [entrywiseL1Norm]

theorem entrywiseL1Norm_eq_add_pos_neg (A : Matrix ι ι ℝ) :
    entrywiseL1Norm A =
      entrywiseL1Norm (posPartMatrix A) + entrywiseL1Norm (negPartMatrix A) := by
  simp only [entrywiseL1Norm, ← Finset.sum_add_distrib, posPartMatrix_apply, negPartMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (le_max_right (A i j) 0), abs_of_nonneg (le_max_right (-A i j) 0)]
  simpa only [Matrix.add_apply, posPartMatrix_apply, negPartMatrix_apply,
    magnitudeSkeleton_apply] using
    congr_arg (fun M : Matrix ι ι ℝ ↦ M i j) (posPartMatrix_add_negPartMatrix A).symm

@[simp]
theorem entrywiseL1Norm_magnitudeSwapAttack (A : Matrix ι ι ℝ) :
    entrywiseL1Norm (magnitudeSwapAttack A) = entrywiseL1Norm A := by
  have hsum : ∀ M : Matrix ι ι ℝ, entrywiseL1Norm M = ∑ e ∈ edgeSupport M, |M e.1 e.2| := fun M ↦ by
    rw [entrywiseL1Norm_def, ← Fintype.sum_prod_type', edgeSupport_def]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he; simp [he]
  rw [hsum (magnitudeSwapAttack A), edgeSupport_magnitudeSwapAttack, hsum A,
    ← Finset.sum_attach (edgeSupport A)]
  symm; rw [← Finset.sum_attach (edgeSupport A)]
  let σ := activeEdgeMagEquiv A
  let revEquiv : Fin (edgeSupport A).card ≃ Fin (edgeSupport A).card :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  refine (Equiv.sum_comp (σ.symm.trans (revEquiv.trans σ))
    (fun e : edgeSupport A ↦ |A e.1.1 e.1.2|)).symm.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [magnitudeSwapAttack_def, Matrix.of_apply]
  split_ifs with h
  · have he : (⟨(e.1.1, e.1.2), mem_edgeSupport.mpr h⟩ : edgeSupport A) = e := by ext <;> rfl
    simp only [abs_mul, abs_realSign, h, ↓reduceIte, one_mul, abs_abs, he]; rfl
  · exact (h (mem_edgeSupport.mp e.2)).elim

private lemma abs_sub_eq_abs_pos_add_abs_neg (x y : ℝ) :
    |x - y| = |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy)]
  · rw [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_left (neg_nonneg.mpr hy), abs_of_nonneg (by linarith), sub_zero, abs_of_nonneg hx,
      zero_sub, abs_neg, abs_of_nonneg (neg_nonneg.mpr hy)]; ring
  · rw [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.mpr hx),
      max_eq_right (neg_nonpos.mpr hy), abs_of_nonpos (by linarith), zero_sub, abs_neg,
      abs_of_nonneg hy, sub_zero, abs_of_nonneg (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_right hx, max_eq_right hy, max_eq_left (neg_nonneg.mpr hx),
      max_eq_left (neg_nonneg.mpr hy), sub_self, abs_zero, zero_add, ← neg_sub (-y) (-x), abs_neg]
    congr 1; ring

/-- `‖Ahat - Astar‖_{[1]} = ‖Ahat⁺ - Astar⁺‖_{[1]} + ‖Ahat⁻ - Astar⁻‖_{[1]}`
(`network_comparison/dissimilarity.tex:41`, `eq:pos_neg_decomposition_entrywise_L1_norm`). -/
theorem entrywiseL1Norm_sub_eq_add_pos_neg (Ahat Astar : Matrix ι ι ℝ) :
    entrywiseL1Norm (Ahat - Astar) =
      entrywiseL1Norm (posPartMatrix Ahat - posPartMatrix Astar) +
        entrywiseL1Norm (negPartMatrix Ahat - negPartMatrix Astar) := by
  simp only [entrywiseL1Norm, ← Finset.sum_add_distrib, Matrix.sub_apply, posPartMatrix_apply,
    negPartMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    abs_sub_eq_abs_pos_add_abs_neg (Ahat i j) (Astar i j)

/-- Entrywise `L_1` relative error (`dissimilarity.tex:31`, `eq:relative_error_definition`). -/
def relativeL1Error (Ahat Astar : Matrix ι ι ℝ) : ℝ :=
  entrywiseL1Norm (Ahat - Astar) / entrywiseL1Norm Astar
theorem relativeL1Error_def (Ahat Astar : Matrix ι ι ℝ) :
    relativeL1Error Ahat Astar = entrywiseL1Norm (Ahat - Astar) / entrywiseL1Norm Astar := (rfl)

/-- Positive-part weight `c₁ = ‖Astar⁺‖_{[1]} / ‖Astar‖_{[1]}` (`dissimilarity.tex:54`). -/
abbrev relativeL1PosCoeff (Astar : Matrix ι ι ℝ) : ℝ :=
  entrywiseL1Norm (posPartMatrix Astar) / entrywiseL1Norm Astar

/-- Negative-part weight `c₂ = ‖Astar⁻‖_{[1]} / ‖Astar‖_{[1]}` (`dissimilarity.tex:54`). -/
abbrev relativeL1NegCoeff (Astar : Matrix ι ι ℝ) : ℝ :=
  entrywiseL1Norm (negPartMatrix Astar) / entrywiseL1Norm Astar

theorem relativeL1Coeffs_nonneg_and_sum_one {Astar : Matrix ι ι ℝ} (hA : Astar ≠ 0) :
    0 ≤ relativeL1PosCoeff Astar ∧ 0 ≤ relativeL1NegCoeff Astar ∧
      relativeL1PosCoeff Astar + relativeL1NegCoeff Astar = 1 := by
  have hnorm : 0 < entrywiseL1Norm Astar := entrywiseL1Norm_pos_iff.mpr hA
  refine ⟨div_nonneg (entrywiseL1Norm_nonneg _) hnorm.le,
    div_nonneg (entrywiseL1Norm_nonneg _) hnorm.le, ?_⟩
  rw [← add_div, ← entrywiseL1Norm_eq_add_pos_neg, div_self hnorm.ne']

/-- Convex-combination decomposition of `relativeL1Error` when both Jordan parts of `Astar` are
nonzero (`network_comparison/dissimilarity.tex:48`, `eq:conv_comb_decomposition_relative_error`). -/
theorem relativeL1Error_convex_combination (Ahat : Matrix ι ι ℝ) {Astar : Matrix ι ι ℝ}
    (hpos : posPartMatrix Astar ≠ 0) (hneg : negPartMatrix Astar ≠ 0) :
    relativeL1Error Ahat Astar =
      relativeL1PosCoeff Astar * relativeL1Error (posPartMatrix Ahat) (posPartMatrix Astar) +
        relativeL1NegCoeff Astar * relativeL1Error (negPartMatrix Ahat) (negPartMatrix Astar) := by
  have hp : entrywiseL1Norm (posPartMatrix Astar) ≠ 0 := (entrywiseL1Norm_pos_iff.mpr hpos).ne'
  have hn : entrywiseL1Norm (negPartMatrix Astar) ≠ 0 := (entrywiseL1Norm_pos_iff.mpr hneg).ne'
  rw [relativeL1Error_def, entrywiseL1Norm_sub_eq_add_pos_neg, add_div, relativeL1Error_def,
    relativeL1Error_def]
  congr 1 <;> [rw [mul_comm, div_mul_div_cancel₀ hp]; rw [mul_comm, div_mul_div_cancel₀ hn]]

/-- Scale-free normalized entrywise `L_1` distance (`dissimilarity.tex:63`). -/
def normalizedL1Error (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  entrywiseL1Norm ((entrywiseL1Norm A₁)⁻¹ • A₁ - (entrywiseL1Norm A₂)⁻¹ • A₂)
theorem normalizedL1Error_def (A₁ A₂ : Matrix ι ι ℝ) :
    normalizedL1Error A₁ A₂ =
      entrywiseL1Norm ((entrywiseL1Norm A₁)⁻¹ • A₁ - (entrywiseL1Norm A₂)⁻¹ • A₂) := (rfl)

theorem normalizedL1Error_eq_relativeL1Error (A₁ : Matrix ι ι ℝ) {A₂ : Matrix ι ι ℝ}
    (hA₂ : A₂ ≠ 0) :
    relativeL1Error ((entrywiseL1Norm A₁)⁻¹ • A₁) ((entrywiseL1Norm A₂)⁻¹ • A₂) =
      normalizedL1Error A₁ A₂ := by
  have hnorm : 0 < entrywiseL1Norm A₂ := entrywiseL1Norm_pos_iff.mpr hA₂
  rw [relativeL1Error_def, normalizedL1Error_def, entrywiseL1Norm_smul, abs_inv,
    abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne', div_one]
theorem normalizedL1Error_comm (A₁ A₂ : Matrix ι ι ℝ) :
    normalizedL1Error A₁ A₂ = normalizedL1Error A₂ A₁ := entrywiseL1Norm_sub_comm _ _
theorem normalizedL1Error_smul_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (A₁ A₂ : Matrix ι ι ℝ) :
    normalizedL1Error (c₁ • A₁) (c₂ • A₂) = normalizedL1Error A₁ A₂ := by
  simp only [normalizedL1Error_def, entrywiseL1Norm_smul, abs_of_pos hc₁, abs_of_pos hc₂, mul_inv,
    smul_smul]
  rw [mul_comm c₁⁻¹, mul_assoc, inv_mul_cancel₀ hc₁.ne', mul_one,
    mul_comm c₂⁻¹, mul_assoc, inv_mul_cancel₀ hc₂.ne', mul_one]

/-- `normalizedL1Error A₁ A₂` always lies in `[0, 2]` (`dissimilarity.tex:80`). -/
theorem normalizedL1Error_bounds (A₁ A₂ : Matrix ι ι ℝ) :
    0 ≤ normalizedL1Error A₁ A₂ ∧ normalizedL1Error A₁ A₂ ≤ 2 := by
  refine ⟨entrywiseL1Norm_nonneg _, ?_⟩
  have hunit : ∀ A : Matrix ι ι ℝ, entrywiseL1Norm ((entrywiseL1Norm A)⁻¹ • A) ≤ 1 := fun A ↦ by
    by_cases hA : A = 0 <;> [simp [hA]; skip]
    have hpos : 0 < entrywiseL1Norm A := entrywiseL1Norm_pos_iff.mpr hA
    rw [entrywiseL1Norm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  rw [normalizedL1Error_def, sub_eq_add_neg]
  exact (entrywiseL1Norm_add_le _ _).trans
    ((entrywiseL1Norm_neg ((entrywiseL1Norm A₂)⁻¹ • A₂)).symm ▸
      (add_le_add (hunit A₁) (hunit A₂)).trans_eq (by norm_num))
end EntrywiseL1

/-! ### Projection Lemma, Tie-Averaged Ranks, Concatenated Covariance, and Mixed-Sign Spearman -/

section SpearmanLemmas
/-- Unnormalized centered inner product (`lemmas.tex:16`, `eq:projection_lemma_statement`). -/
def centeredDot {α : Type*} [Fintype α] (x y : α → ℝ) : ℝ :=
  ∑ i, (x i - sampleMean x) * (y i - sampleMean y)
theorem centeredDot_def {α : Type*} [Fintype α] (x y : α → ℝ) :
    centeredDot x y = ∑ i, (x i - sampleMean x) * (y i - sampleMean y) := (rfl)
theorem centeredDot_comm {α : Type*} [Fintype α] (x y : α → ℝ) :
    centeredDot x y = centeredDot y x := by simp only [centeredDot_def, mul_comm]
theorem sampleCov_eq_centeredDot_div {α : Type*} [Fintype α] (x y : α → ℝ) :
    sampleCov x y = centeredDot x y / (Fintype.card α : ℝ) := by
  rw [sampleCov_def, condSampleCov_def, centeredDot_def, Finset.card_univ]
  simp only [sampleMean_def, condSampleMean_def, Finset.card_univ]
theorem sampleVar_eq_centeredDot_div {α : Type*} [Fintype α] (x : α → ℝ) :
    sampleVar x = centeredDot x x / (Fintype.card α : ℝ) := by
  rw [sampleVar_def, centeredDot_def]; simp only [sq]

/-- Projection Lemma (`network_comparison/lemmas.tex:10`, `lem:projection_lemma`). -/
theorem projection_lemma {α : Type*} [Fintype α] [Nonempty α] (x y : α → ℝ) :
    centeredDot x y = (∑ i, (x i - sampleMean x) * y i) ∧
      centeredDot x y = ∑ i, x i * (y i - sampleMean y) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_zero : ∀ u : α → ℝ, ∑ i, (u i - sampleMean u) = 0 := fun u ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sampleMean_def, mul_div_cancel₀ _ hcard, sub_self]
  have hleft : ∀ u v : α → ℝ, centeredDot u v = ∑ i, (u i - sampleMean u) * v i := fun u v ↦ by
    simp only [centeredDot_def, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_zero u, zero_mul, sub_zero]
  exact ⟨hleft x y, (centeredDot_comm x y).trans
    ((hleft y x).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))⟩

/-- 1-based tie-averaged rank of entry `i` in `v : α → ℝ` (`dissimilarity.tex:102`). -/
def tieAvgRank {α : Type*} [Fintype α] (v : α → ℝ) (i : α) : ℝ :=
  ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ) +
    (((Finset.univ.filter fun j ↦ v j = v i).card : ℝ) + 1) / 2
theorem tieAvgRank_def {α : Type*} [Fintype α] (v : α → ℝ) (i : α) :
    tieAvgRank v i = ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ) +
      (((Finset.univ.filter fun j ↦ v j = v i).card : ℝ) + 1) / 2 := (rfl)

/-- Sum of a tie-averaged rank vector of length `L` equals `L * (L + 1) / 2`
(`network_comparison/lemmas.tex:75`, `lem:means_of_rank_vectors`). -/
theorem sum_tieAvgRank {α : Type*} [Fintype α] (v : α → ℝ) :
    ∑ i, tieAvgRank v i = (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1) / 2 := by
  let f : α → α → ℝ := fun i j ↦ if v j < v i then 2 else if v j = v i then 1 else 0
  have hrow : ∀ i : α, 2 * tieAvgRank v i = 1 + ∑ j : α, f i j := fun i ↦ by
    rw [tieAvgRank_def, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
    have hcomb : 2 * ∑ j : α, (↑(if v j < v i then 1 else 0 : ℕ) : ℝ) +
        ∑ j : α, (↑(if v j = v i then 1 else 0 : ℕ) : ℝ) = ∑ j : α, f i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (v j) (v i) with h | h | h
      · simp [f, h, h.ne]
      · simp [f, h]
      · simp [f, not_lt.mpr h.le, h.ne']
    linarith
  have hsym : ∀ i j : α, f i j + f j i = 2 := fun i j ↦ by
    rcases lt_trichotomy (v i) (v j) with h | h | h
    · simp [f, h, not_lt.mpr h.le, h.ne']
    · simp [f, h]; norm_num
    · simp [f, h, not_lt.mpr h.le, h.ne']
  have h2sum : 2 * ∑ i : α, ∑ j : α, f i j = 2 * ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) := by
    rw [two_mul]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hsym, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_r : 2 * ∑ i : α, tieAvgRank v i =
      (Fintype.card α : ℝ) + ∑ i : α, ∑ j : α, f i j := by
    rw [Finset.mul_sum]; simp_rw [hrow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Every tie-averaged rank vector on nonempty `α` has mean `(|α| + 1) / 2` (`lemmas.tex:75`). -/
theorem sampleMean_tieAvgRank {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    sampleMean (tieAvgRank v) = ((Fintype.card α : ℝ) + 1) / 2 := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sampleMean_def, sum_tieAvgRank]; field_simp [hcard]
theorem sampleMean_tieAvgRank_eq_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (v : α → ℝ) (w : β → ℝ) :
    sampleMean (tieAvgRank v) = sampleMean (tieAvgRank w) := by
  rw [sampleMean_def, sampleMean_def, sum_tieAvgRank, sum_tieAvgRank, hcard]

/-- Additivity of unnormalized centered covariance on `Sum.elim x₁ y₁` and `Sum.elim x₂ y₂`
(`network_comparison/lemmas.tex:98`, `lem:additivity_covariance_concatenated_vectors`). -/
theorem centeredDot_sumElim_add {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (x₁ x₂ : α → ℝ) (y₁ y₂ : β → ℝ)
    (hmean : sampleMean x₁ = sampleMean y₁ ∨ sampleMean x₂ = sampleMean y₂) :
    centeredDot (Sum.elim x₁ y₁) (Sum.elim x₂ y₂) = centeredDot x₁ x₂ + centeredDot y₁ y₂ := by
  have aux : ∀ {u₁ u₂ : α → ℝ} {w₁ w₂ : β → ℝ}, sampleMean u₁ = sampleMean w₁ →
      centeredDot (Sum.elim u₁ w₁) (Sum.elim u₂ w₂) = centeredDot u₁ u₂ + centeredDot w₁ w₂ := by
    intro u₁ u₂ w₁ w₂ huw
    have hI : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hJ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hIJ : (Fintype.card α : ℝ) + (Fintype.card β : ℝ) ≠ 0 := by
      linarith [show 0 < (Fintype.card α : ℝ) from Nat.cast_pos.mpr Fintype.card_pos,
        show 0 < (Fintype.card β : ℝ) from Nat.cast_pos.mpr Fintype.card_pos]
    have hmean_cat : sampleMean (Sum.elim u₁ w₁) = sampleMean u₁ := by
      rw [sampleMean_def, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [show ∑ i, u₁ i = (Fintype.card α : ℝ) * sampleMean u₁ by
          rw [sampleMean_def, mul_div_cancel₀ _ hI],
        show ∑ j, w₁ j = (Fintype.card β : ℝ) * sampleMean u₁ by
          rw [huw, sampleMean_def, mul_div_cancel₀ _ hJ],
        ← add_mul, mul_div_cancel_left₀ _ hIJ]
    rw [(projection_lemma (Sum.elim u₁ w₁) (Sum.elim u₂ w₂)).1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hmean_cat]
    rw [huw]; nth_rw 1 [← huw]
    rw [← (projection_lemma u₁ u₂).1, ← (projection_lemma w₁ w₂).1]
  rcases hmean with h₁ | h₂
  · exact aux h₁
  · rw [centeredDot_comm, aux h₂, centeredDot_comm x₂ x₁, centeredDot_comm y₂ y₁]

theorem sampleCov_sumElim_same {α : Type*} [Fintype α] (x₁ x₂ y₁ y₂ : α → ℝ)
    (hmean : sampleMean x₁ = sampleMean y₁ ∨ sampleMean x₂ = sampleMean y₂) :
    sampleCov (Sum.elim x₁ y₁) (Sum.elim x₂ y₂) = (sampleCov x₁ x₂ + sampleCov y₁ y₂) / 2 := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [sampleCov_def, condSampleCov_def]
  · rw [sampleCov_eq_centeredDot_div, centeredDot_sumElim_add x₁ x₂ y₁ y₂ hmean,
      sampleCov_eq_centeredDot_div, sampleCov_eq_centeredDot_div, Fintype.card_sum, Nat.cast_add,
      ← two_mul, ← add_div, div_div, mul_comm (Fintype.card α : ℝ) 2]

/-- `√(a c) + √(b d) ≤ √(a + b) √(c + d)` (`lemmas.tex:170`, `eq:subconvex_equiv_inequality`). -/
theorem sqrt_mul_add_sqrt_mul_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    Real.sqrt (a * c) + Real.sqrt (b * d) ≤ Real.sqrt (a + b) * Real.sqrt (c + d) := by
  rw [← Real.sqrt_mul (add_nonneg ha hb), Real.le_sqrt (by positivity) (by positivity)]
  have hsq : 0 ≤ (Real.sqrt (a * d) - Real.sqrt (b * c)) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (a * d) * Real.sqrt (b * c) = Real.sqrt (a * c) * Real.sqrt (b * d) := by
    rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul ha, Real.sqrt_mul hb]; ring
  nlinarith [Real.sq_sqrt (mul_nonneg ha hc), Real.sq_sqrt (mul_nonneg hb hd),
    Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hb hc)]

/-- Subconvex combination inequality (`lemmas.tex:146`, `lem:subconvex`). -/
theorem subconvex_sqrt_coeffs_le_one {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hab : 0 < a + b) (hcd : 0 < c + d) :
    let cPlus := Real.sqrt (a * c) / (Real.sqrt (a + b) * Real.sqrt (c + d))
    let cMinus := Real.sqrt (b * d) / (Real.sqrt (a + b) * Real.sqrt (c + d))
    0 ≤ cPlus ∧ 0 ≤ cMinus ∧ cPlus + cMinus ≤ 1 := by
  have hden : 0 < Real.sqrt (a + b) * Real.sqrt (c + d) :=
    mul_pos (Real.sqrt_pos.mpr hab) (Real.sqrt_pos.mpr hcd)
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hden.le, div_nonneg (Real.sqrt_nonneg _) hden.le, ?_⟩
  rw [← add_div, div_le_one hden]; exact sqrt_mul_add_sqrt_mul_le ha hb hc hd

end SpearmanLemmas

section MixedSignSpearman
variable {ι : Type*} [Fintype ι]

/-- Empirical Pearson correlation, `0` on zero variance (`methods.tex:69`). -/
def sampleCorr {α : Type*} [Fintype α] (u v : α → ℝ) : ℝ :=
  sampleCov u v / (Real.sqrt (sampleVar u) * Real.sqrt (sampleVar v))
theorem sampleCorr_def {α : Type*} [Fintype α] (u v : α → ℝ) :
    sampleCorr u v = sampleCov u v / (Real.sqrt (sampleVar u) * Real.sqrt (sampleVar v)) := (rfl)

private lemma sampleCov_eq_zero_of_sampleVar_left_zero {α : Type*} [Fintype α] {u : α → ℝ}
    (hu : sampleVar u = 0) (v : α → ℝ) : sampleCov u v = 0 := by
  rcases isEmpty_or_nonempty α with _ | _
  · simp [sampleCov_def, condSampleCov_def]
  · have hcard : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ d, (u d - sampleMean u) ^ 2 = 0 :=
      (div_eq_zero_iff.mp (sampleVar_def u ▸ hu)).resolve_right hcard.ne'
    have hpt : ∀ d : α, u d - sampleMean u = 0 := fun d ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i - sampleMean u)).mp hsum d
        (Finset.mem_univ d))
    rw [sampleCov_eq_centeredDot_div, centeredDot_def]; simp [hpt]

theorem sampleCorr_eq_zero_of_sampleVar_eq_zero {α : Type*} [Fintype α] {u v : α → ℝ}
    (h : sampleVar u = 0 ∨ sampleVar v = 0) : sampleCorr u v = 0 := by
  rcases h with hu | hv <;> [simp [sampleCorr_def, hu]; simp [sampleCorr_def, hv]]

/-- Sparsity-adjusted active index union (`dissimilarity.tex:94`, `eq:non_zero_indices`). -/
def activeEdgeUnion (A₁ A₂ : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e ↦ A₁ e.1 e.2 ≠ 0 ∨ A₂ e.1 e.2 ≠ 0
theorem activeEdgeUnion_def (A₁ A₂ : Matrix ι ι ℝ) :
    activeEdgeUnion A₁ A₂ = Finset.univ.filter fun e ↦ A₁ e.1 e.2 ≠ 0 ∨ A₂ e.1 e.2 ≠ 0 := (rfl)

@[simp, grind =]
theorem mem_activeEdgeUnion {A₁ A₂ : Matrix ι ι ℝ} {e : ι × ι} :
    e ∈ activeEdgeUnion A₁ A₂ ↔ A₁ e.1 e.2 ≠ 0 ∨ A₂ e.1 e.2 ≠ 0 := by simp [activeEdgeUnion]

theorem activeEdgeUnion_eq_union [DecidableEq ι] (A₁ A₂ : Matrix ι ι ℝ) :
    activeEdgeUnion A₁ A₂ = edgeSupport A₁ ∪ edgeSupport A₂ := by ext e; simp

/-- Sparsity-adjusted rank vector `ℛ_{G₁, G₂}(A)` (`dissimilarity.tex:106`, `eq:9`). -/
def sparsityRank (A₁ A₂ A : Matrix ι ι ℝ) : activeEdgeUnion A₁ A₂ → ℝ :=
  tieAvgRank fun e : activeEdgeUnion A₁ A₂ ↦ A e.1.1 e.1.2
theorem sparsityRank_def (A₁ A₂ A : Matrix ι ι ℝ) :
    sparsityRank A₁ A₂ A = tieAvgRank fun e : activeEdgeUnion A₁ A₂ ↦ A e.1.1 e.1.2 := (rfl)

/-- Raw sparsity-adjusted Spearman correlation (`network_comparison/methods.tex:65`). -/
abbrev rawSpearman (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  sampleCorr (sparsityRank A₁ A₂ A₁) (sparsityRank A₁ A₂ A₂)
/-- Positive sparsity-adjusted Spearman (`dissimilarity.tex:116`). -/
abbrev posSpearman (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  sampleCorr (sparsityRank A₁ A₂ (posPartMatrix A₁)) (sparsityRank A₁ A₂ (posPartMatrix A₂))
/-- Negative sparsity-adjusted Spearman (`dissimilarity.tex:135`). -/
abbrev negSpearman (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  sampleCorr (sparsityRank A₁ A₂ (negPartMatrix A₁)) (sparsityRank A₁ A₂ (negPartMatrix A₂))

/-- Mixed-sign sparsity-adjusted Spearman (`dissimilarity.tex:184`, `eq:mixed_sign_spearman`). -/
def mixedSignSpearman (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  sampleCorr
    (Sum.elim (sparsityRank A₁ A₂ (posPartMatrix A₁)) (sparsityRank A₁ A₂ (negPartMatrix A₁)))
    (Sum.elim (sparsityRank A₁ A₂ (posPartMatrix A₂)) (sparsityRank A₁ A₂ (negPartMatrix A₂)))
theorem mixedSignSpearman_def (A₁ A₂ : Matrix ι ι ℝ) :
    mixedSignSpearman A₁ A₂ = sampleCorr
      (Sum.elim (sparsityRank A₁ A₂ (posPartMatrix A₁)) (sparsityRank A₁ A₂ (negPartMatrix A₁)))
      (Sum.elim (sparsityRank A₁ A₂ (posPartMatrix A₂)) (sparsityRank A₁ A₂ (negPartMatrix A₂))) :=
  (rfl)

/-- Positive subconvex weight `c₊` (`dissimilarity.tex:260`, `eq:mixed_sign_spearman_coeffs`). -/
abbrev spearmanPosCoeff (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  (Real.sqrt (sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₁))) *
      Real.sqrt (sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₂)))) /
    (Real.sqrt (sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₁)) +
        sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₁))) *
      Real.sqrt (sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₂)) +
        sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₂))))
/-- Negative subconvex weight `c₋` (`dissimilarity.tex:279`, `eq:mixed_sign_spearman_coeffs`). -/
abbrev spearmanNegCoeff (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  (Real.sqrt (sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₁))) *
      Real.sqrt (sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₂)))) /
    (Real.sqrt (sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₁)) +
        sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₁))) *
      Real.sqrt (sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₂)) +
        sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₂))))

private lemma sampleVar_nonneg {α : Type*} [Fintype α] (u : α → ℝ) : 0 ≤ sampleVar u := by
  rw [sampleVar_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- `spearmanPosCoeff` and `spearmanNegCoeff` are non-negative and sum to at most `1`
(`network_comparison/lemmas.tex:146`, `lem:subconvex`). -/
theorem spearmanCoeffs_nonneg_and_sum_le_one (A₁ A₂ : Matrix ι ι ℝ) :
    0 ≤ spearmanPosCoeff A₁ A₂ ∧ 0 ≤ spearmanNegCoeff A₁ A₂ ∧
      spearmanPosCoeff A₁ A₂ + spearmanNegCoeff A₁ A₂ ≤ 1 := by
  have ha := sampleVar_nonneg (sparsityRank A₁ A₂ (posPartMatrix A₁))
  have hb := sampleVar_nonneg (sparsityRank A₁ A₂ (negPartMatrix A₁))
  have hc := sampleVar_nonneg (sparsityRank A₁ A₂ (posPartMatrix A₂))
  have hd := sampleVar_nonneg (sparsityRank A₁ A₂ (negPartMatrix A₂))
  dsimp only [spearmanPosCoeff, spearmanNegCoeff]
  rw [← Real.sqrt_mul ha, ← Real.sqrt_mul hb]
  by_cases hden : 0 < sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₁)) +
      sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₁)) ∧
      0 < sampleVar (sparsityRank A₁ A₂ (posPartMatrix A₂)) +
      sampleVar (sparsityRank A₁ A₂ (negPartMatrix A₂))
  · exact subconvex_sqrt_coeffs_le_one ha hb hc hd hden.1 hden.2
  · rcases not_and_or.mp hden with hab | hcd <;>
      [rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hab), zero_mul];
       rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hcd), mul_zero]] <;> norm_num

/-- Exact subconvex combination decomposition (`dissimilarity.tex:208`,
`eq:conv_comb_mixed_sign_spearman`). -/
theorem mixedSignSpearman_subconvex_decomposition (A₁ A₂ : Matrix ι ι ℝ) :
    mixedSignSpearman A₁ A₂ = spearmanPosCoeff A₁ A₂ * posSpearman A₁ A₂ +
      spearmanNegCoeff A₁ A₂ * negSpearman A₁ A₂ := by
  set r₁p := sparsityRank A₁ A₂ (posPartMatrix A₁)
  set r₁n := sparsityRank A₁ A₂ (negPartMatrix A₁)
  set r₂p := sparsityRank A₁ A₂ (posPartMatrix A₂)
  set r₂n := sparsityRank A₁ A₂ (negPartMatrix A₂)
  have hm₁ : sampleMean r₁p = sampleMean r₁n := sampleMean_tieAvgRank_eq_of_card_eq rfl _ _
  have hm₂ : sampleMean r₂p = sampleMean r₂n := sampleMean_tieAvgRank_eq_of_card_eq rfl _ _
  have hcov := sampleCov_sumElim_same r₁p r₂p r₁n r₂n (Or.inl hm₁)
  have hvar₁ : sampleVar (Sum.elim r₁p r₁n) = (sampleVar r₁p + sampleVar r₁n) / 2 := by
    simpa only [sampleVar_eq_centeredDot_div, sampleCov_eq_centeredDot_div] using
      sampleCov_sumElim_same r₁p r₁p r₁n r₁n (Or.inl hm₁)
  have hvar₂ : sampleVar (Sum.elim r₂p r₂n) = (sampleVar r₂p + sampleVar r₂n) / 2 := by
    simpa only [sampleVar_eq_centeredDot_div, sampleCov_eq_centeredDot_div] using
      sampleCov_sumElim_same r₂p r₂p r₂n r₂n (Or.inl hm₂)
  have hden_half : Real.sqrt ((sampleVar r₁p + sampleVar r₁n) / 2) *
      Real.sqrt ((sampleVar r₂p + sampleVar r₂n) / 2) =
      (Real.sqrt (sampleVar r₁p + sampleVar r₁n) * Real.sqrt (sampleVar r₂p + sampleVar r₂n)) / 2 :=
    by rw [Real.sqrt_div (add_nonneg (sampleVar_nonneg _) (sampleVar_nonneg _)),
      Real.sqrt_div (add_nonneg (sampleVar_nonneg _) (sampleVar_nonneg _)),
      div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [spearmanPosCoeff, spearmanNegCoeff, posSpearman, negSpearman]
  rw [mixedSignSpearman_def, sampleCorr_def, hcov, hvar₁, hvar₂, hden_half,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), add_div, sampleCorr_def, sampleCorr_def]
  have hzero : ∀ {u w : activeEdgeUnion A₁ A₂ → ℝ},
      Real.sqrt (sampleVar u) * Real.sqrt (sampleVar w) = 0 → sampleCov u w = 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp h0 with hu | hw
    · exact sampleCov_eq_zero_of_sampleVar_left_zero
        ((Real.sqrt_eq_zero (sampleVar_nonneg _)).mp hu) _
    · rw [sampleCov_eq_centeredDot_div, centeredDot_comm, ← sampleCov_eq_centeredDot_div]
      exact sampleCov_eq_zero_of_sampleVar_left_zero
        ((Real.sqrt_eq_zero (sampleVar_nonneg _)).mp hw) _
  rw [div_eq_coeff_mul_div (b := Real.sqrt (sampleVar r₁p) * Real.sqrt (sampleVar r₂p)) hzero,
    div_eq_coeff_mul_div (b := Real.sqrt (sampleVar r₁n) * Real.sqrt (sampleVar r₂n)) hzero]

end MixedSignSpearman

/-! ### Unweighted and Weighted Mixed-Sign Jaccard, FDR, and FMR -/

section Jaccard
variable {ι : Type*} [Fintype ι]

/-- Unweighted unsigned Jaccard similarity (`dissimilarity.tex:370`). -/
def unsignedJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ.filter fun e : ι × ι ↦ A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 ≠ 0).card : ℝ) /
    ((activeEdgeUnion A₁ A₂).card : ℝ)
theorem unsignedJaccard_def (A₁ A₂ : Matrix ι ι ℝ) :
    unsignedJaccard A₁ A₂ =
      ((Finset.univ.filter fun e : ι × ι ↦ A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 ≠ 0).card : ℝ) /
        ((activeEdgeUnion A₁ A₂).card : ℝ) := (rfl)

theorem unsignedJaccard_eq_inter_div_union [DecidableEq ι] (A₁ A₂ : Matrix ι ι ℝ) :
    unsignedJaccard A₁ A₂ = ((edgeSupport A₁ ∩ edgeSupport A₂).card : ℝ) /
      ((edgeSupport A₁ ∪ edgeSupport A₂).card : ℝ) := by
  rw [unsignedJaccard_def, activeEdgeUnion_eq_union]; congr 3; ext e; simp

/-- Positive unweighted Jaccard similarity (`dissimilarity.tex:417`). -/
abbrev posJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  unsignedJaccard (posPartMatrix A₁) (posPartMatrix A₂)
/-- Negative unweighted Jaccard similarity (`dissimilarity.tex:428`). -/
abbrev negJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  unsignedJaccard (negPartMatrix A₁) (negPartMatrix A₂)

/-- Mixed-sign unweighted Jaccard similarity (`dissimilarity.tex:452`). -/
def mixedSignJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  (((Finset.univ.filter fun e : ι × ι ↦
        posPartMatrix A₁ e.1 e.2 ≠ 0 ∧ posPartMatrix A₂ e.1 e.2 ≠ 0).card : ℝ) +
      ((Finset.univ.filter fun e : ι × ι ↦
        negPartMatrix A₁ e.1 e.2 ≠ 0 ∧ negPartMatrix A₂ e.1 e.2 ≠ 0).card : ℝ)) /
    (((activeEdgeUnion (posPartMatrix A₁) (posPartMatrix A₂)).card : ℝ) +
      ((activeEdgeUnion (negPartMatrix A₁) (negPartMatrix A₂)).card : ℝ))
theorem mixedSignJaccard_def (A₁ A₂ : Matrix ι ι ℝ) :
    mixedSignJaccard A₁ A₂ =
      (((Finset.univ.filter fun e : ι × ι ↦
            posPartMatrix A₁ e.1 e.2 ≠ 0 ∧ posPartMatrix A₂ e.1 e.2 ≠ 0).card : ℝ) +
          ((Finset.univ.filter fun e : ι × ι ↦
            negPartMatrix A₁ e.1 e.2 ≠ 0 ∧ negPartMatrix A₂ e.1 e.2 ≠ 0).card : ℝ)) /
        (((activeEdgeUnion (posPartMatrix A₁) (posPartMatrix A₂)).card : ℝ) +
          ((activeEdgeUnion (negPartMatrix A₁) (negPartMatrix A₂)).card : ℝ)) := (rfl)

theorem mixedSignJaccard_eq_inter_union [DecidableEq ι] (A₁ A₂ : Matrix ι ι ℝ) :
    mixedSignJaccard A₁ A₂ =
      (((edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂)).card : ℝ) +
          ((edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂)).card : ℝ)) /
        (((edgeSupport (posPartMatrix A₁) ∪ edgeSupport (posPartMatrix A₂)).card : ℝ) +
          ((edgeSupport (negPartMatrix A₁) ∪ edgeSupport (negPartMatrix A₂)).card : ℝ)) := by
  rw [mixedSignJaccard_def, activeEdgeUnion_eq_union, activeEdgeUnion_eq_union]
  have hfilter : ∀ B₁ B₂ : Matrix ι ι ℝ,
      (Finset.univ.filter fun e : ι × ι ↦ B₁ e.1 e.2 ≠ 0 ∧ B₂ e.1 e.2 ≠ 0) =
        edgeSupport B₁ ∩ edgeSupport B₂ := fun B₁ B₂ ↦ by ext e; simp
  rw [hfilter, hfilter]

/-- `mixedSignJaccard` equals `unsignedJaccard` on `A₁⁺ ⊕ A₁⁻` and `A₂⁺ ⊕ A₂⁻`
(`network_comparison/dissimilarity.tex:452`). -/
theorem mixedSignJaccard_eq_directSum (A₁ A₂ : Matrix ι ι ℝ) :
    unsignedJaccard (networkDirectSum (posPartMatrix A₁) (negPartMatrix A₁))
      (networkDirectSum (posPartMatrix A₂) (negPartMatrix A₂)) = mixedSignJaccard A₁ A₂ := by
  simp only [networkDirectSum_def, unsignedJaccard_def, mixedSignJaccard_def, activeEdgeUnion_def,
    Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]; simp [Nat.cast_add]

/-- Positive convex-combination weight for `mixedSignJaccard` (`dissimilarity.tex:476`). -/
abbrev jaccardPosCoeff (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  ((activeEdgeUnion (posPartMatrix A₁) (posPartMatrix A₂)).card : ℝ) /
    (((activeEdgeUnion (posPartMatrix A₁) (posPartMatrix A₂)).card : ℝ) +
      ((activeEdgeUnion (negPartMatrix A₁) (negPartMatrix A₂)).card : ℝ))
/-- Negative convex-combination weight for `mixedSignJaccard` (`dissimilarity.tex:477`). -/
abbrev jaccardNegCoeff (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  ((activeEdgeUnion (negPartMatrix A₁) (negPartMatrix A₂)).card : ℝ) /
    (((activeEdgeUnion (posPartMatrix A₁) (posPartMatrix A₂)).card : ℝ) +
      ((activeEdgeUnion (negPartMatrix A₁) (negPartMatrix A₂)).card : ℝ))

/-- Convex-combination decomposition of `mixedSignJaccard` (`dissimilarity.tex:470`). -/
theorem mixedSignJaccard_convex_combination (A₁ A₂ : Matrix ι ι ℝ) :
    mixedSignJaccard A₁ A₂ =
      jaccardPosCoeff A₁ A₂ * posJaccard A₁ A₂ + jaccardNegCoeff A₁ A₂ * negJaccard A₁ A₂ := by
  have hsub : ∀ B₁ B₂ : Matrix ι ι ℝ, ((activeEdgeUnion B₁ B₂).card : ℝ) = 0 →
      ((Finset.univ.filter fun e : ι × ι ↦ B₁ e.1 e.2 ≠ 0 ∧ B₂ e.1 e.2 ≠ 0).card : ℝ) = 0 := by
    intro B₁ B₂ h0
    have hle : (Finset.univ.filter fun e : ι × ι ↦ B₁ e.1 e.2 ≠ 0 ∧ B₂ e.1 e.2 ≠ 0).card ≤
        (activeEdgeUnion B₁ B₂).card := Finset.card_le_card fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact mem_activeEdgeUnion.mpr (Or.inl he.1)
    exact Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero ((Nat.cast_eq_zero.mp h0) ▸ hle))
  dsimp only [jaccardPosCoeff, jaccardNegCoeff, posJaccard, negJaccard]
  rw [mixedSignJaccard_def, add_div, unsignedJaccard_def, unsignedJaccard_def,
    div_eq_coeff_mul_div (hsub (posPartMatrix A₁) (posPartMatrix A₂)),
    div_eq_coeff_mul_div (hsub (negPartMatrix A₁) (negPartMatrix A₂))]

/-- Weighted unsigned Jaccard similarity (`dissimilarity.tex:393`). -/
def weightedUnsignedJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  (∑ i, ∑ j, min (A₁ i j) (A₂ i j)) / (∑ i, ∑ j, max (A₁ i j) (A₂ i j))
theorem weightedUnsignedJaccard_def (A₁ A₂ : Matrix ι ι ℝ) :
    weightedUnsignedJaccard A₁ A₂ =
      (∑ i, ∑ j, min (A₁ i j) (A₂ i j)) / (∑ i, ∑ j, max (A₁ i j) (A₂ i j)) := (rfl)

/-- Weighted unsigned Jaccard on unsigned skeletons equals unweighted unsigned Jaccard
(`network_comparison/dissimilarity.tex:405`, `eq:unsigned_unweighted_skels`). -/
@[simp]
theorem weightedUnsignedJaccard_unsignedSkeleton (A₁ A₂ : Matrix ι ι ℝ) :
    weightedUnsignedJaccard (unsignedSkeleton A₁) (unsignedSkeleton A₂) =
      unsignedJaccard A₁ A₂ := by
  rw [weightedUnsignedJaccard_def, unsignedJaccard_def, Finset.card_filter, activeEdgeUnion_def,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_ <;>
    (by_cases h1 : A₁ i j = 0 <;> by_cases h2 : A₂ i j = 0 <;> simp [h1, h2])

/-- Positive weighted Jaccard similarity (`dissimilarity.tex:422`). -/
abbrev weightedPosJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  weightedUnsignedJaccard (posPartMatrix A₁) (posPartMatrix A₂)
/-- Negative weighted Jaccard similarity (`dissimilarity.tex:433`). -/
abbrev weightedNegJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  weightedUnsignedJaccard (negPartMatrix A₁) (negPartMatrix A₂)

@[simp]
theorem weightedPosJaccard_signedSkeleton (A₁ A₂ : Matrix ι ι ℝ) :
    weightedPosJaccard (signedSkeleton A₁) (signedSkeleton A₂) = posJaccard A₁ A₂ := by
  simp [weightedPosJaccard, posJaccard]
@[simp]
theorem weightedNegJaccard_signedSkeleton (A₁ A₂ : Matrix ι ι ℝ) :
    weightedNegJaccard (signedSkeleton A₁) (signedSkeleton A₂) = negJaccard A₁ A₂ := by
  simp [weightedNegJaccard, negJaccard]

/-- Mixed-sign weighted Jaccard similarity (`dissimilarity.tex:486`). -/
def weightedMixedSignJaccard (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  ((∑ i, ∑ j, min (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
      (∑ i, ∑ j, min (negPartMatrix A₁ i j) (negPartMatrix A₂ i j))) /
    ((∑ i, ∑ j, max (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
      (∑ i, ∑ j, max (negPartMatrix A₁ i j) (negPartMatrix A₂ i j)))
theorem weightedMixedSignJaccard_def (A₁ A₂ : Matrix ι ι ℝ) :
    weightedMixedSignJaccard A₁ A₂ =
      ((∑ i, ∑ j, min (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
          (∑ i, ∑ j, min (negPartMatrix A₁ i j) (negPartMatrix A₂ i j))) /
        ((∑ i, ∑ j, max (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
          (∑ i, ∑ j, max (negPartMatrix A₁ i j) (negPartMatrix A₂ i j))) := (rfl)

theorem weightedMixedSignJaccard_eq_directSum (A₁ A₂ : Matrix ι ι ℝ) :
    weightedUnsignedJaccard (networkDirectSum (posPartMatrix A₁) (negPartMatrix A₁))
      (networkDirectSum (posPartMatrix A₂) (negPartMatrix A₂)) =
      weightedMixedSignJaccard A₁ A₂ := by
  simp [networkDirectSum_def, weightedUnsignedJaccard_def, weightedMixedSignJaccard_def,
    Fintype.sum_sum_type]

/-- Mixed-sign weighted Jaccard on signed skeletons equals mixed-sign unweighted Jaccard
(`network_comparison/dissimilarity.tex:505`, `eq:weighted_mixed_to_unweighted`). -/
@[simp]
theorem weightedMixedSignJaccard_signedSkeleton (A₁ A₂ : Matrix ι ι ℝ) :
    weightedMixedSignJaccard (signedSkeleton A₁) (signedSkeleton A₂) = mixedSignJaccard A₁ A₂ := by
  rw [← weightedMixedSignJaccard_eq_directSum, ← mixedSignJaccard_eq_directSum]
  have hskel : ∀ A : Matrix ι ι ℝ,
      networkDirectSum (posPartMatrix (signedSkeleton A)) (negPartMatrix (signedSkeleton A)) =
        unsignedSkeleton (networkDirectSum (posPartMatrix A) (negPartMatrix A)) := fun A ↦ by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [networkDirectSum_def, posPartMatrix_signedSkeleton, negPartMatrix_signedSkeleton]
  rw [hskel A₁, hskel A₂, weightedUnsignedJaccard_unsignedSkeleton]

/-- Positive convex-combination weight for `weightedMixedSignJaccard` (`dissimilarity.tex:516`). -/
abbrev weightedJaccardPosCoeff (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  (∑ i, ∑ j, max (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) /
    ((∑ i, ∑ j, max (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
      (∑ i, ∑ j, max (negPartMatrix A₁ i j) (negPartMatrix A₂ i j)))
/-- Negative convex-combination weight for `weightedMixedSignJaccard` (`dissimilarity.tex:528`). -/
abbrev weightedJaccardNegCoeff (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  (∑ i, ∑ j, max (negPartMatrix A₁ i j) (negPartMatrix A₂ i j)) /
    ((∑ i, ∑ j, max (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
      (∑ i, ∑ j, max (negPartMatrix A₁ i j) (negPartMatrix A₂ i j)))

/-- Convex-combination decomposition of `weightedMixedSignJaccard` (`dissimilarity.tex:509`). -/
theorem weightedMixedSignJaccard_convex_combination (A₁ A₂ : Matrix ι ι ℝ) :
    weightedMixedSignJaccard A₁ A₂ =
      weightedJaccardPosCoeff A₁ A₂ * weightedPosJaccard A₁ A₂ +
        weightedJaccardNegCoeff A₁ A₂ * weightedNegJaccard A₁ A₂ := by
  have hmin0 : ∀ B₁ B₂ : Matrix ι ι ℝ, (∀ i j, 0 ≤ B₁ i j) → (∀ i j, 0 ≤ B₂ i j) →
      (∑ i, ∑ j, max (B₁ i j) (B₂ i j)) = 0 → (∑ i, ∑ j, min (B₁ i j) (B₂ i j)) = 0 :=
    fun B₁ B₂ hB₁ hB₂ hM ↦ le_antisymm
      ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_max).trans_eq hM)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ le_min (hB₁ i j) (hB₂ i j))
  dsimp only [weightedJaccardPosCoeff, weightedJaccardNegCoeff, weightedPosJaccard,
    weightedNegJaccard]
  rw [weightedMixedSignJaccard_def, add_div, weightedUnsignedJaccard_def,
    weightedUnsignedJaccard_def,
    div_eq_coeff_mul_div (hmin0 _ _ (posPartMatrix_nonneg A₁) (posPartMatrix_nonneg A₂)),
    div_eq_coeff_mul_div (hmin0 _ _ (negPartMatrix_nonneg A₁) (negPartMatrix_nonneg A₂))]

/-- Unsigned false discovery rate `FH / (TH + FH)` (`dissimilarity.tex:551`, `eq:unsigned_FDR`). -/
abbrev unsignedFDR (Ahat Astar : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ.filter fun e : ι × ι ↦ Ahat e.1 e.2 ≠ 0 ∧ Astar e.1 e.2 = 0).card : ℝ) /
    ((edgeSupport Ahat).card : ℝ)
/-- Unsigned false miss rate `FM / (TH + FM)` (`dissimilarity.tex:556`). -/
abbrev unsignedFMR (Ahat Astar : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ.filter fun e : ι × ι ↦ Astar e.1 e.2 ≠ 0 ∧ Ahat e.1 e.2 = 0).card : ℝ) /
    ((edgeSupport Astar).card : ℝ)

/-- Mixed-sign false discovery rate (`dissimilarity.tex:566`, `eq:mixed_sign_FDR`). -/
def mixedSignFDR (Ahat Astar : Matrix ι ι ℝ) : ℝ :=
  (((Finset.univ.filter fun e : ι × ι ↦ 0 < Ahat e.1 e.2 ∧ Astar e.1 e.2 ≤ 0).card : ℝ) +
      ((Finset.univ.filter fun e : ι × ι ↦ Ahat e.1 e.2 < 0 ∧ 0 ≤ Astar e.1 e.2).card : ℝ)) /
    ((edgeSupport Ahat).card : ℝ)
theorem mixedSignFDR_def (Ahat Astar : Matrix ι ι ℝ) :
    mixedSignFDR Ahat Astar =
      (((Finset.univ.filter fun e : ι × ι ↦ 0 < Ahat e.1 e.2 ∧ Astar e.1 e.2 ≤ 0).card : ℝ) +
          ((Finset.univ.filter fun e : ι × ι ↦ Ahat e.1 e.2 < 0 ∧ 0 ≤ Astar e.1 e.2).card : ℝ)) /
        ((edgeSupport Ahat).card : ℝ) := (rfl)

/-- Mixed-sign false miss rate (`dissimilarity.tex:571`, `eq:mixed_sign_false_miss_rate`). -/
def mixedSignFMR (Ahat Astar : Matrix ι ι ℝ) : ℝ :=
  (((Finset.univ.filter fun e : ι × ι ↦ 0 < Astar e.1 e.2 ∧ Ahat e.1 e.2 ≤ 0).card : ℝ) +
      ((Finset.univ.filter fun e : ι × ι ↦ Astar e.1 e.2 < 0 ∧ 0 ≤ Ahat e.1 e.2).card : ℝ)) /
    ((edgeSupport Astar).card : ℝ)
theorem mixedSignFMR_def (Ahat Astar : Matrix ι ι ℝ) :
    mixedSignFMR Ahat Astar =
      (((Finset.univ.filter fun e : ι × ι ↦ 0 < Astar e.1 e.2 ∧ Ahat e.1 e.2 ≤ 0).card : ℝ) +
          ((Finset.univ.filter fun e : ι × ι ↦ Astar e.1 e.2 < 0 ∧ 0 ≤ Ahat e.1 e.2).card : ℝ)) /
        ((edgeSupport Astar).card : ℝ) := (rfl)

/-- `mixedSignFDR` convex decomposition (`network_comparison/dissimilarity.tex:574`). -/
theorem mixedSignFDR_convex_combination (Ahat Astar : Matrix ι ι ℝ) :
    mixedSignFDR Ahat Astar =
      (((edgeSupport (posPartMatrix Ahat)).card : ℝ) / ((edgeSupport Ahat).card : ℝ)) *
          unsignedFDR (posPartMatrix Ahat) (posPartMatrix Astar) +
        (((edgeSupport (negPartMatrix Ahat)).card : ℝ) / ((edgeSupport Ahat).card : ℝ)) *
          unsignedFDR (negPartMatrix Ahat) (negPartMatrix Astar) := by
  have hp : (Finset.univ.filter fun e : ι × ι ↦
      posPartMatrix Ahat e.1 e.2 ≠ 0 ∧ posPartMatrix Astar e.1 e.2 = 0) =
        Finset.univ.filter fun e : ι × ι ↦ 0 < Ahat e.1 e.2 ∧ Astar e.1 e.2 ≤ 0 := by
    ext e; simp [posPartMatrix_apply, not_le]
  have hn : (Finset.univ.filter fun e : ι × ι ↦
      negPartMatrix Ahat e.1 e.2 ≠ 0 ∧ negPartMatrix Astar e.1 e.2 = 0) =
        Finset.univ.filter fun e : ι × ι ↦ Ahat e.1 e.2 < 0 ∧ 0 ≤ Astar e.1 e.2 := by
    ext e; simp [negPartMatrix_apply, not_le]
  have hsub : ∀ B₁ B₂ : Matrix ι ι ℝ, ((edgeSupport B₁).card : ℝ) = 0 →
      ((Finset.univ.filter fun e : ι × ι ↦ B₁ e.1 e.2 ≠ 0 ∧ B₂ e.1 e.2 = 0).card : ℝ) = 0 := by
    intro B₁ B₂ h0
    have hle : (Finset.univ.filter fun e : ι × ι ↦ B₁ e.1 e.2 ≠ 0 ∧ B₂ e.1 e.2 = 0).card ≤
        (edgeSupport B₁).card := Finset.card_le_card fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact mem_edgeSupport.mpr he.1
    exact Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero ((Nat.cast_eq_zero.mp h0) ▸ hle))
  dsimp only [unsignedFDR]
  rw [mixedSignFDR_def, ← hp, ← hn, add_div,
    div_eq_coeff_mul_div (hsub (posPartMatrix Ahat) (posPartMatrix Astar)),
    div_eq_coeff_mul_div (hsub (negPartMatrix Ahat) (negPartMatrix Astar))]

theorem mixedSignFMR_eq_mixedSignFDR_swap (Ahat Astar : Matrix ι ι ℝ) :
    mixedSignFMR Ahat Astar = mixedSignFDR Astar Ahat := (rfl)
theorem mixedSignFMR_convex_combination (Ahat Astar : Matrix ι ι ℝ) :
    mixedSignFMR Ahat Astar =
      (((edgeSupport (posPartMatrix Astar)).card : ℝ) / ((edgeSupport Astar).card : ℝ)) *
          unsignedFMR (posPartMatrix Ahat) (posPartMatrix Astar) +
        (((edgeSupport (negPartMatrix Astar)).card : ℝ) / ((edgeSupport Astar).card : ℝ)) *
          unsignedFMR (negPartMatrix Ahat) (negPartMatrix Astar) :=
  mixedSignFDR_convex_combination Astar Ahat

end Jaccard

/-! ### Mixed-Sign DeltaCon, Lemmas 8.5–8.6, and Negative-`ε` Counterexample -/

section DeltaConDefs
variable {ι : Type*} [Fintype ι]

/-- Maximum absolute row sum `‖A‖_∞` (`lemmas.tex:199`, `eq:inf_norm_defn`). -/
def matrixInfNorm (A : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ : Finset ι).sup fun i : ι ↦ ∑ j : ι, ‖A i j‖₊ : ℝ≥0)
theorem matrixInfNorm_def (A : Matrix ι ι ℝ) :
    matrixInfNorm A = ((Finset.univ : Finset ι).sup fun i : ι ↦ ∑ j : ι, ‖A i j‖₊ : ℝ≥0) := (rfl)
theorem matrixInfNorm_nonneg (A : Matrix ι ι ℝ) : 0 ≤ matrixInfNorm A := NNReal.coe_nonneg _

theorem matrixInfNorm_eq_sup'_sum_abs [Nonempty ι] (A : Matrix ι ι ℝ) :
    matrixInfNorm A = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |A i j| := by
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hrhs : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, |A i j| :=
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
        (Finset.le_sup' (fun i : ι ↦ ∑ j, |A i j|) (Finset.mem_univ i₀))
    rw [matrixInfNorm_def, ← NNReal.coe_mk _ hrhs, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _; rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_sum]
    simpa only [coe_nnNorm, Real.norm_eq_abs] using
      Finset.le_sup' (fun k : ι ↦ ∑ j, |A k j|) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simpa [matrixInfNorm_def, NNReal.coe_sum] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : ι ↦ ∑ j : ι, ‖A k j‖₊) (Finset.mem_univ i))

/-- Frobenius matrix norm `√(∑_{i,j} A_{ij}^2)` (`network_comparison/lemmas.tex:243`). -/
abbrev frobeniusMatrixNorm (A : Matrix ι ι ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- Signed square-root transform `sign(x) √|x|` (`network_comparison/dissimilarity.tex:667`). -/
def signedSqrt (x : ℝ) : ℝ := realSign x * Real.sqrt |x|
theorem signedSqrt_def (x : ℝ) : signedSqrt x = realSign x * Real.sqrt |x| := (rfl)

/-- Boosting property `|x| ≤ |signedSqrt x|` for `|x| ≤ 1` (`dissimilarity.tex:672`). -/
theorem abs_le_abs_signedSqrt {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ |signedSqrt x| := by
  by_cases h0 : x = 0 <;> [simp [signedSqrt, h0]; skip]
  simp only [signedSqrt_def, abs_mul, abs_realSign, h0, ↓reduceIte, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.le_sqrt (abs_nonneg x) (abs_nonneg x)]
  nlinarith [abs_nonneg x]

/-- Unsigned Matusita distance (`dissimilarity.tex:652`, `eq:matusita_distance_definition`). -/
abbrev unsignedMatusitaDist (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (Real.sqrt (S₁ i j) - Real.sqrt (S₂ i j)) ^ 2)

/-- Signed Matusita distance (`dissimilarity.tex:669`, `eq:signed_matusita_distance_definition`). -/
def signedMatusitaDist (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (signedSqrt (S₁ i j) - signedSqrt (S₂ i j)) ^ 2)
theorem signedMatusitaDist_def (S₁ S₂ : Matrix ι ι ℝ) :
    signedMatusitaDist S₁ S₂ =
      Real.sqrt (∑ i, ∑ j, (signedSqrt (S₁ i j) - signedSqrt (S₂ i j)) ^ 2) := (rfl)

theorem signedMatusitaDist_eq_unsignedMatusitaDist_of_nonneg {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : ∀ i j, 0 ≤ S₁ i j) (h₂ : ∀ i j, 0 ≤ S₂ i j) :
    signedMatusitaDist S₁ S₂ = unsignedMatusitaDist S₁ S₂ := by
  have hsq : ∀ {x : ℝ}, 0 ≤ x → signedSqrt x = Real.sqrt x := fun hx ↦ by
    rcases hx.eq_or_lt with rfl | hpos <;>
      [simp [signedSqrt]; simp [signedSqrt, realSign_of_pos hpos, abs_of_pos hpos]]
  rw [signedMatusitaDist_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hsq (h₁ i j), hsq (h₂ i j)]

/-- Default step size `ε = (2 + ‖A‖_∞)⁻¹` (`dissimilarity.tex:663`). -/
def deltaConDefaultEps (A : Matrix ι ι ℝ) : ℝ := (2 + matrixInfNorm A)⁻¹
theorem deltaConDefaultEps_def (A : Matrix ι ι ℝ) :
    deltaConDefaultEps A = (2 + matrixInfNorm A)⁻¹ := (rfl)

section DecidableDeltaCon
variable [DecidableEq ι]
/-- FaBP/DeltaCon matrix `W` (`dissimilarity.tex:630`, `eq:W_matrix_definition`). -/
def deltaConW (eps : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (eps / (1 - eps ^ 2)) • A - (eps ^ 2 / (1 - eps ^ 2)) • outDegreeMatrix A
theorem deltaConW_def (eps : ℝ) (A : Matrix ι ι ℝ) :
    deltaConW eps A =
      (eps / (1 - eps ^ 2)) • A - (eps ^ 2 / (1 - eps ^ 2)) • outDegreeMatrix A := (rfl)
/-- DeltaCon similarity matrix `S = (I - W)⁻¹` (`dissimilarity.tex:635`). -/
def deltaConSim (eps : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 - deltaConW eps A)⁻¹
theorem deltaConSim_def (eps : ℝ) (A : Matrix ι ι ℝ) :
    deltaConSim eps A = (1 - deltaConW eps A)⁻¹ := (rfl)
/-- Mixed-sign weighted DeltaCon distance (`dissimilarity.tex:669`). -/
def mixedSignDeltaCon (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  signedMatusitaDist (deltaConSim (deltaConDefaultEps A₁) A₁)
    (deltaConSim (deltaConDefaultEps A₂) A₂)
theorem mixedSignDeltaCon_def (A₁ A₂ : Matrix ι ι ℝ) :
    mixedSignDeltaCon A₁ A₂ =
      signedMatusitaDist (deltaConSim (deltaConDefaultEps A₁) A₁)
        (deltaConSim (deltaConDefaultEps A₂) A₂) := (rfl)
/-- Mixed-sign unweighted DeltaCon distance (`network_comparison/methods.tex:85`). -/
abbrev unweightedMixedSignDeltaCon (A₁ A₂ : Matrix ι ι ℝ) : ℝ :=
  mixedSignDeltaCon (signedSkeleton A₁) (signedSkeleton A₂)
end DecidableDeltaCon
end DeltaConDefs

section DeltaConOperator
open scoped Matrix.Norms.Operator
section GeneralIndex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
@[simp]
theorem matrixInfNorm_eq_linftyOpNorm (A : Matrix ι ι ℝ) : matrixInfNorm A = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, matrixInfNorm_def]

private lemma row_sum_abs_deltaConW_le {eps : ℝ} (heps : |eps| < 1) (A : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |deltaConW eps A i j| ≤ (|eps| / (1 - |eps|)) * ‖A‖ := by
  have h1sq : 0 < 1 - eps ^ 2 := by
    have : eps ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg eps]
    linarith
  have h1abs : 0 < 1 - |eps| := by linarith
  have h1add : 0 < 1 + |eps| := by linarith [abs_nonneg eps]
  have hrow_le : ∑ j, |A i j| ≤ ‖A‖ := by
    rw [Matrix.linfty_opNorm_def]
    simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : ι ↦ ∑ j : ι, ‖A k j‖₊) (Finset.mem_univ i))
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |deltaConW eps A i j|) (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, |deltaConW eps A i j| =
      (|eps| / (1 - eps ^ 2)) * ∑ j ∈ Finset.univ.erase i, |A i j| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [deltaConW_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      outDegreeMatrix_apply_of_ne A (Finset.ne_of_mem_erase hj).symm, mul_zero, sub_zero,
      abs_mul, abs_div, abs_of_pos h1sq]
  have hdiag : |deltaConW eps A i i| ≤
      (|eps| / (1 - eps ^ 2)) * (|A i i| + |eps| * ∑ j, |A i j|) := by
    have hrew : deltaConW eps A i i = (eps / (1 - eps ^ 2)) * (A i i - eps * ∑ j, A i j) := by
      simp only [deltaConW_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        outDegreeMatrix_apply_same]; ring
    rw [hrew, abs_mul, abs_div, abs_of_pos h1sq]; gcongr
    exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact Finset.abs_sum_le_sum_abs _ _)
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ |A i j|) (Finset.mem_univ i)
  have hfac : (|eps| / (1 - eps ^ 2)) * (1 + |eps|) = |eps| / (1 - |eps|) := by
    rw [show 1 - eps ^ 2 = (1 - |eps|) * (1 + |eps|) by rw [← sq_abs eps]; ring]
    field_simp [h1abs.ne', h1add.ne']
  calc
    |deltaConW eps A i i| + ∑ j ∈ Finset.univ.erase i, |deltaConW eps A i j|
      ≤ (|eps| / (1 - eps ^ 2)) * ((|A i i| + ∑ j ∈ Finset.univ.erase i, |A i j|) +
          |eps| * ∑ j, |A i j|) := by rw [hoff]; linarith
    _ = (|eps| / (1 - |eps|)) * ∑ j, |A i j| := by rw [hsplit, ← hfac]; ring
    _ ≤ (|eps| / (1 - |eps|)) * ‖A‖ :=
      mul_le_mul_of_nonneg_left hrow_le (div_nonneg (abs_nonneg eps) h1abs.le)

theorem norm_deltaConW_le {eps : ℝ} (heps : |eps| < 1) (A : Matrix ι ι ℝ) :
    ‖deltaConW eps A‖ ≤ (|eps| / (1 - |eps|)) * ‖A‖ := by
  have h1abs : 0 < 1 - |eps| := by linarith
  have hrhs : 0 ≤ (|eps| / (1 - |eps|)) * ‖A‖ :=
    mul_nonneg (div_nonneg (abs_nonneg eps) h1abs.le) (norm_nonneg A)
  rw [Matrix.linfty_opNorm_def]
  change (((Finset.univ : Finset ι).sup fun i : ι ↦ ∑ j : ι, ‖deltaConW eps A i j‖₊ : ℝ≥0) : ℝ) ≤ _
  rw [← NNReal.coe_mk _ hrhs, NNReal.coe_le_coe, Finset.sup_le_iff]; intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_mk]
  simpa [NNReal.coe_sum] using row_sum_abs_deltaConW_le heps A i

/-- Two-sided Neumann-series convergence for `|eps| < (1 + ‖A‖)⁻¹` (`lemmas.tex:191`). -/
theorem deltacon_neumann_converges_of_abs_lt {eps : ℝ} {A : Matrix ι ι ℝ}
    (heps : |eps| < (1 + ‖A‖)⁻¹) :
    ‖deltaConW eps A‖ < 1 ∧ spectralRadius ℝ (deltaConW eps A) < 1 ∧
      IsUnit (1 - deltaConW eps A) ∧
      HasSum (fun k : ℕ ↦ deltaConW eps A ^ k) (deltaConSim eps A) := by
  have h1A : 0 < 1 + ‖A‖ := by linarith [norm_nonneg A]
  have habs1 : |eps| < 1 := heps.trans_le (inv_le_one_of_one_le₀ (by linarith [norm_nonneg A]))
  have h1abs : 0 < 1 - |eps| := by linarith
  have hmul : |eps| * (1 + ‖A‖) < 1 := by rwa [inv_eq_one_div, lt_div_iff₀ h1A] at heps
  have hnorm : ‖deltaConW eps A‖ < 1 := (norm_deltaConW_le habs1 A).trans_lt
    (by rw [div_mul_eq_mul_div, div_lt_one h1abs]; linarith)
  refine ⟨hnorm, (spectralRadius_le_nnNorm (𝕜 := ℝ) _).trans_lt (by exact_mod_cast hnorm),
    isUnit_one_sub_of_norm_lt_one hnorm, ?_⟩
  rw [deltaConSim_def, Matrix.nonsing_inv_eq_ringInverse]
  exact hasSum_geom_series_inverse (deltaConW eps A) hnorm

/-- Sharp non-negative Neumann-series convergence (`lemmas.tex:191`, `lem:deltacon`). -/
theorem deltacon_neumann_converges {eps : ℝ} {A : Matrix ι ι ℝ} (heps0 : 0 ≤ eps)
    (heps : eps < (1 + ‖A‖)⁻¹) :
    ‖deltaConW eps A‖ < 1 ∧ spectralRadius ℝ (deltaConW eps A) < 1 ∧
      IsUnit (1 - deltaConW eps A) ∧
      HasSum (fun k : ℕ ↦ deltaConW eps A ^ k) (deltaConSim eps A) :=
  deltacon_neumann_converges_of_abs_lt ((abs_of_nonneg heps0).symm ▸ heps)

/-- Default step size `deltaConDefaultEps A = (2 + ‖A‖_∞)⁻¹` guarantees convergence
(`network_comparison/dissimilarity.tex:663`, `eq:mixed_sign_deltacon_epsilon`). -/
theorem deltaConDefaultEps_converges (A : Matrix ι ι ℝ) :
    ‖deltaConW (deltaConDefaultEps A) A‖ < 1 ∧
      spectralRadius ℝ (deltaConW (deltaConDefaultEps A) A) < 1 ∧
      IsUnit (1 - deltaConW (deltaConDefaultEps A) A) ∧
      HasSum (fun k : ℕ ↦ deltaConW (deltaConDefaultEps A) A ^ k)
        (deltaConSim (deltaConDefaultEps A) A) := by
  have hA : 0 ≤ ‖A‖ := norm_nonneg A
  refine deltacon_neumann_converges ?_ ?_ <;>
    rw [deltaConDefaultEps_def, matrixInfNorm_eq_linftyOpNorm]
  · positivity
  · exact inv_strictAnti₀ (by linarith) (by linarith)

end GeneralIndex

section CounterexamplesAndSharpness

private lemma not_isUnit_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) : ¬ IsUnit M := by
  rintro ⟨u, rfl⟩
  exact hv <| (Matrix.one_mulVec v).symm.trans <| by
    rw [← Units.inv_mul u, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]

private lemma offDiagFin2_norm (c : ℝ) :
    ‖(Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else c)‖ = |c| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else c
  rw [← matrixInfNorm_eq_linftyOpNorm, matrixInfNorm_eq_sup'_sum_abs]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |A i j| = |c| := fun i ↦ by
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hrow i).le)
    ((hrow 0).symm.trans_le
      (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |A i j|) (Finset.mem_univ 0)))

private lemma fin2_eigenpair_props {W : Matrix (Fin 2) (Fin 2) ℝ} {s lam : ℝ}
    (hs : |s| = 1) (hlam : |lam| = 1) (hW : W *ᵥ ![1, s] = lam • ![1, s]) :
    lam ∈ spectrum ℝ W ∧ (∀ k : ℕ, 1 ≤ ‖W ^ k‖) ∧ ¬ Summable (fun k : ℕ ↦ W ^ k) := by
  let v : Fin 2 → ℝ := ![1, s]
  have hv_ne : v ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [v] at this
  have hker : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) lam - W) *ᵥ v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, hW]
    ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpow : ∀ k : ℕ, (W ^ k) *ᵥ v = (lam ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hW, smul_smul, ← pow_succ]
  have hge : ∀ k : ℕ, 1 ≤ ‖W ^ k‖ := fun k ↦ by
    let B := W ^ k
    have h0 : (B *ᵥ v) 0 = B 0 0 + B 0 1 * s := by
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hrow : |B 0 0| + |B 0 1| ≤ ‖B‖ := by
      rw [← matrixInfNorm_eq_linftyOpNorm, matrixInfNorm_eq_sup'_sum_abs]; simp [Fin.sum_univ_two]
    have h1 : |(B *ᵥ v) 0| = 1 := by simp [B, hpow k, v, abs_pow, hlam]
    calc
      1 = |B 0 0 + B 0 1 * s| := h1.symm.trans (congr_arg abs h0)
      _ ≤ |B 0 0| + |B 0 1 * s| := abs_add_le _ _
      _ = |B 0 0| + |B 0 1| := by rw [abs_mul, hs, mul_one]
      _ ≤ ‖B‖ := hrow
  refine ⟨spectrum.mem_iff.mpr (not_isUnit_of_mulVec_eq_zero hv_ne hker), hge, fun hsum ↦ ?_⟩
  linarith [ge_of_tendsto' (tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero) hge]

private lemma spectralRadius_eq_one_of_mem {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : ‖W‖ ≤ 1)
    {c : ℝ} (hc : |c| = 1) (hmem : c ∈ spectrum ℝ W) : spectralRadius ℝ W = 1 := by
  refine le_antisymm ((spectralRadius_le_nnNorm (𝕜 := ℝ) W).trans (by exact_mod_cast hW)) ?_
  rw [spectralRadius_eq_of_unital]; refine le_iSup₂_of_le c hmem ?_
  have hnn : (‖c‖₊ : ℝ) = 1 := by simpa [coe_nnNorm, Real.norm_eq_abs] using hc
  exact_mod_cast hnn.ge

/-- Source-errata counterexample on `Fin 2` at `eps = -1 / 3` (`lemmas.tex:193`). -/
theorem deltacon_neg_eps_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -2
    let eps : ℝ := -1 / 3
    eps < (1 + ‖A‖)⁻¹ ∧ 1 - eps ^ 2 ≠ 0 ∧ (1 : ℝ) ∈ spectrum ℝ (deltaConW eps A) ∧
      ¬ IsUnit (1 - deltaConW eps A) ∧ ¬ Summable (fun k : ℕ ↦ deltaConW eps A ^ k) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -2
  set eps : ℝ := -1 / 3
  have hnormA : ‖A‖ = 2 := by simpa [A] using offDiagFin2_norm (-2)
  have hWv : deltaConW eps A *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaConW_def, A, eps] <;> norm_num
  obtain ⟨hmem, _, hnsum⟩ := fin2_eigenpair_props (by norm_num) (by norm_num) hWv
  have hnu : ¬ IsUnit (1 - deltaConW eps A) := by rwa [spectrum.mem_iff, map_one] at hmem
  exact ⟨by rw [hnormA]; norm_num [eps], by norm_num [eps], hmem, hnu, hnsum⟩

/-- Boundary sharpness at `eps = (1 + ‖A‖)⁻¹` with off-diagonal `-9` (`lemmas.tex:254`). -/
theorem deltacon_sharp_neg :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -9
    let eps : ℝ := (1 + ‖A‖)⁻¹
    eps = 1 / 10 ∧ (1 : ℝ) ∈ spectrum ℝ (deltaConW eps A) ∧
      spectralRadius ℝ (deltaConW eps A) = 1 ∧ ¬ IsUnit (1 - deltaConW eps A) ∧
      ¬ Summable (fun k : ℕ ↦ deltaConW eps A ^ k) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -9
  have hnormA : ‖A‖ = 9 := by simpa [A] using offDiagFin2_norm (-9)
  set eps : ℝ := (1 + ‖A‖)⁻¹
  have heps : eps = 1 / 10 := by rw [show eps = (1 + ‖A‖)⁻¹ from rfl, hnormA]; norm_num
  have hWv : deltaConW eps A *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaConW_def, A, heps] <;> norm_num
  obtain ⟨hmem, _, hnsum⟩ := fin2_eigenpair_props (by norm_num) (by norm_num) hWv
  have hnormW : ‖deltaConW eps A‖ ≤ 1 :=
    (norm_deltaConW_le (by rw [heps]; norm_num) A).trans (by rw [heps, hnormA]; norm_num)
  have hnu : ¬ IsUnit (1 - deltaConW eps A) := by rwa [spectrum.mem_iff, map_one] at hmem
  exact ⟨heps, hmem, spectralRadius_eq_one_of_mem hnormW (by norm_num) hmem, hnu, hnsum⟩

/-- Boundary sharpness at `eps = (1 + ‖A‖)⁻¹` with off-diagonal `+9` (`lemmas.tex:300`). -/
theorem deltacon_sharp_pos :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 9
    let eps : ℝ := (1 + ‖A‖)⁻¹
    eps = 1 / 10 ∧ (-1 : ℝ) ∈ spectrum ℝ (deltaConW eps A) ∧
      spectralRadius ℝ (deltaConW eps A) = 1 ∧ (∀ k : ℕ, ‖deltaConW eps A ^ k‖ = 1) ∧
      ¬ Summable (fun k : ℕ ↦ deltaConW eps A ^ k) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 9
  have hnormA : ‖A‖ = 9 := by simpa [A] using offDiagFin2_norm 9
  set eps : ℝ := (1 + ‖A‖)⁻¹
  have heps : eps = 1 / 10 := by rw [show eps = (1 + ‖A‖)⁻¹ from rfl, hnormA]; norm_num
  have hWv : deltaConW eps A *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaConW_def, A, heps] <;> norm_num
  obtain ⟨hmem, hge, hnsum⟩ := fin2_eigenpair_props (by norm_num) (by norm_num) hWv
  have hnormW_le : ‖deltaConW eps A‖ ≤ 1 :=
    (norm_deltaConW_le (by rw [heps]; norm_num) A).trans (by rw [heps, hnormA]; norm_num)
  have hnorm_pow : ∀ k : ℕ, ‖deltaConW eps A ^ k‖ = 1 := fun k ↦
    le_antisymm ((norm_pow_le _ k).trans ((pow_le_pow_left₀ (norm_nonneg _) hnormW_le k).trans_eq
      (one_pow k))) (hge k)
  exact ⟨heps, hmem, spectralRadius_eq_one_of_mem hnormW_le (by norm_num) hmem, hnorm_pow, hnsum⟩

/-- Existential boundary-sharpness witness (`lemmas.tex:254`, `lem:deltacon_sharp`). -/
theorem deltacon_sharp_exists :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      spectralRadius ℝ (deltaConW (1 + ‖A‖)⁻¹ A) = 1 ∧
        ¬ Summable (fun k : ℕ ↦ deltaConW (1 + ‖A‖)⁻¹ A ^ k) :=
  ⟨Matrix.of fun i j ↦ if i = j then 0 else -9, deltacon_sharp_neg.2.2.1,
    deltacon_sharp_neg.2.2.2.2⟩
end CounterexamplesAndSharpness
end DeltaConOperator

section DeltaConFrobenius
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
@[simp]
theorem frobeniusMatrixNorm_eq_frobeniusNorm (A : Matrix ι ι ℝ) :
    frobeniusMatrixNorm A = ‖A‖ := by
  dsimp only [frobeniusMatrixNorm]; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Frobenius-norm sufficient condition `0 ≤ eps < (1 + √|ι| ‖A‖_∞)⁻¹` (`lemmas.tex:245`). -/
theorem deltacon_frobenius_converges [Nonempty ι] {eps : ℝ} {A : Matrix ι ι ℝ}
    (heps0 : 0 ≤ eps) (heps : eps < (1 + Real.sqrt (Fintype.card ι) * matrixInfNorm A)⁻¹) :
    ‖deltaConW eps A‖ < 1 ∧ spectralRadius ℝ (deltaConW eps A) < 1 ∧
      IsUnit (1 - deltaConW eps A) ∧
      HasSum (fun k : ℕ ↦ deltaConW eps A ^ k) (deltaConSim eps A) := by
  have hS : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsqrtS : 1 ≤ Real.sqrt (Fintype.card ι) := by simpa using Real.sqrt_le_sqrt hS
  have hA0 : 0 ≤ matrixInfNorm A := matrixInfNorm_nonneg A
  have hden_pos : 0 < 1 + Real.sqrt (Fintype.card ι) * matrixInfNorm A := by positivity
  have habs1 : |eps| < 1 := by
    rw [abs_of_nonneg heps0]; exact heps.trans_le (inv_le_one_of_one_le₀ (by nlinarith))
  have h1abs : 0 < 1 - |eps| := by linarith
  have hsq_row : ∀ i : ι, ∑ j, (deltaConW eps A i j) ^ 2 ≤
      ((|eps| / (1 - |eps|)) * matrixInfNorm A) ^ 2 := fun i ↦ by
    have hrow : ∑ j, |deltaConW eps A i j| ≤ (|eps| / (1 - |eps|)) * matrixInfNorm A := by
      simpa [matrixInfNorm_eq_linftyOpNorm] using row_sum_abs_deltaConW_le habs1 A i
    calc
      ∑ j, (deltaConW eps A i j) ^ 2 = ∑ j, |deltaConW eps A i j| ^ 2 := by simp [sq_abs]
      _ ≤ (∑ j, |deltaConW eps A i j|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ ≤ ((|eps| / (1 - |eps|)) * matrixInfNorm A) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hrow 2
  have hfrob_le : ‖deltaConW eps A‖ ≤
      Real.sqrt (Fintype.card ι) * ((|eps| / (1 - |eps|)) * matrixInfNorm A) := by
    rw [← frobeniusMatrixNorm_eq_frobeniusNorm]
    have hsum_le : ∑ i, ∑ j, (deltaConW eps A i j) ^ 2 ≤
        (Fintype.card ι : ℝ) * ((|eps| / (1 - |eps|)) * matrixInfNorm A) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hsq_row i).trans_eq (by simp)
    have hrhs0 : 0 ≤ (|eps| / (1 - |eps|)) * matrixInfNorm A :=
      mul_nonneg (div_nonneg (abs_nonneg eps) h1abs.le) hA0
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hrhs0])
  have hmul : eps * (1 + Real.sqrt (Fintype.card ι) * matrixInfNorm A) < 1 := by
    rwa [inv_eq_one_div, lt_div_iff₀ hden_pos] at heps
  have h1eps : 0 < 1 - eps := by rwa [abs_of_nonneg heps0] at h1abs
  have hnorm : ‖deltaConW eps A‖ < 1 := hfrob_le.trans_lt (by
    rw [abs_of_nonneg heps0,
      show Real.sqrt (Fintype.card ι) * (eps / (1 - eps) * matrixInfNorm A) =
        (eps * (Real.sqrt (Fintype.card ι) * matrixInfNorm A)) / (1 - eps) by ring,
      div_lt_one h1eps]; linarith)
  refine ⟨hnorm, (spectralRadius_le_nnNorm (𝕜 := ℝ) _).trans_lt (by exact_mod_cast hnorm),
    isUnit_one_sub_of_norm_lt_one hnorm, ?_⟩
  rw [deltaConSim_def, Matrix.nonsing_inv_eq_ringInverse]
  exact hasSum_geom_series_inverse (deltaConW eps A) hnorm

end DeltaConFrobenius

end

end Papers.arxiv_2210_09080
