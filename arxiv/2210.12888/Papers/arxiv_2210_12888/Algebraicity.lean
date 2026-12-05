module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.Basic
public import Papers.arxiv_2210_12888.IrrationalExample

import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2210_12888.AlgebraicDegreePoly

/-!
# Algebraicity of Turán Density Coefficients of Mixed Graphs

Formalizes Section 5.2, Theorem 1.9, Example 4.4, and the Section 1 single-graph
algebraic-degree open question
(line 231) of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under standard
Lean axioms:

1. **Matrix algebraicity (`MixedAdjMatrix`)**:
   Whenever a zero-diagonal mixed adjacency matrix `B` satisfies `B.density ρ = 1`, we prove that
   `ρ` is algebraic over `ℤ` and over `ℚ`. Passing to a condensed principal submatrix `B'`, the
   `(r + 1) × r` stationarity-and-simplex linear system `C(ρ) y = b` has unique real solution
   `y* = B'.optVec ρ` (with all entries strictly positive), so deleting a redundant row leaves an
   invertible `r × r` submatrix `A(ρ)`. Lifting `C` and `A` to `ℤ[X]` via `A_poly.adjugate` and
   `Q = A_poly.det` produces residual polynomials `R k ∈ ℤ[X]` vanishing at `ρ`; if every `R k`
   were identically zero, continuity at `ρ > 1` would yield a strictly positive simplex solution at
   some `x ∈ (1, ρ)` with `B'.quadForm x yx = 1`, contradicting `B'.density ρ = 1` via
   `0 < B'.dirQuadForm yx`.
2. **Corollaries for `matrixTheta`, bounded families, and finite mixed graphs**:
   - `MixedAdjMatrix.isAlgebraic_int_matrixTheta_toReal` and
     `MixedAdjMatrix.isAlgebraic_matrixTheta_toReal` for zero-diagonal matrices with a directed arc.
   - `isAlgebraic_int_familyTuranDensityCoeffReal`, `isAlgebraic_familyTuranDensityCoeffReal`, and
     their `_of_collapsible` specializations for families with finite `familyTuranDensityCoeff`.
   - `isAlgebraic_int_turanDensityCoeffReal` and `isAlgebraic_turanDensityCoeffReal`: for every
     finite mixed graph `F` with `turanDensityCoeff F ≠ ⊤`, `turanDensityCoeffReal F` is algebraic
     over `ℤ` and over `ℚ` (handling both the uncollapsible `θ(F) = 1` case directly and
     collapsible/undirected cases uniformly via the family variational characterization).
3. **Concrete mixed matrix graph example (`MixedAdjMatrix.exMatGraph1`, Figure 15)**:
   Constructs the `3 × 3` mixed adjacency matrix `A = (U, D)` with allocation vector `(2, 2, 3)`
   from Example 4.4 and computes its exact vertex count (`7`), undirected edge count (`9`),
   directed edge count (`4`), and `ρ`-weighted edge count (`9 + 4 * ρ`).
4. **Single-graph algebraic-degree open question (`SingleGraphAlgDegreeQuestion`)**:
   Formalizes the open question from Section 1 asking whether every positive algebraic degree
   arises from a single finite mixed graph, together with the unconditional partial cases of
   degree `1` (`singleArcClique 3`) and degree `2` (`exIrrationalF`).

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888` (with matrix API nested in
`Papers.arxiv_2210_12888.MixedAdjMatrix`):

- `MixedAdjMatrix.isAlgebraic_int_of_isCondensed_of_density_eq_one`,
  `MixedAdjMatrix.isAlgebraic_of_isCondensed_of_density_eq_one`
- `MixedAdjMatrix.isAlgebraic_int_of_density_eq_one`,
  `MixedAdjMatrix.isAlgebraic_of_density_eq_one`
- `MixedAdjMatrix.isAlgebraic_int_matrixTheta_toReal`,
  `MixedAdjMatrix.isAlgebraic_matrixTheta_toReal`
- `MixedAdjMatrix.isAlgebraic_witness_dirEdgeTwo`
- `isAlgebraic_int_familyTuranDensityCoeffReal`,
  `isAlgebraic_familyTuranDensityCoeffReal`,
  `isAlgebraic_int_familyTuranDensityCoeffReal_of_collapsible`,
  `isAlgebraic_familyTuranDensityCoeffReal_of_collapsible`
- `isAlgebraic_int_turanDensityCoeffReal`,
  `isAlgebraic_turanDensityCoeffReal`,
  `isAlgebraic_turanDensityCoeffReal_witness_singleArcClique_three`
- `MixedAdjMatrix.exMatGraph1`, `MixedAdjMatrix.exMatGraph1Vec`,
  `MixedAdjMatrix.card_sigma_exMatGraph1Vec`,
  `MixedAdjMatrix.weightedEdgeCount_exMatGraph1_matrixGraph`,
  `MixedAdjMatrix.undirEdgeCount_exMatGraph1_matrixGraph`,
  `MixedAdjMatrix.dirEdgeCount_exMatGraph1_matrixGraph`
- `SingleGraphAlgDegreeQuestion`,
  `exists_single_mixedGraph_algDegree_one`,
  `exists_single_mixedGraph_algDegree_two`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{subsec.algebraic-theta}` (Section 5.2):
    `MixedAdjMatrix.isAlgebraic_int_of_isCondensed_of_density_eq_one`,
    `MixedAdjMatrix.isAlgebraic_of_isCondensed_of_density_eq_one`,
    `MixedAdjMatrix.isAlgebraic_int_of_density_eq_one`,
    `MixedAdjMatrix.isAlgebraic_of_density_eq_one`,
    `MixedAdjMatrix.isAlgebraic_int_matrixTheta_toReal`,
    `MixedAdjMatrix.isAlgebraic_matrixTheta_toReal`,
    `isAlgebraic_int_familyTuranDensityCoeffReal`,
    `isAlgebraic_familyTuranDensityCoeffReal`.
  - `\label{thm.mixedgraph-algebraic}` (Theorem 1.9):
    `isAlgebraic_int_turanDensityCoeffReal`, `isAlgebraic_turanDensityCoeffReal`.
  - `\label{ex.mat-graph-1}` (Example 4.4) and `\label{fig.mat-graph-ex}` (Figure 15):
    `MixedAdjMatrix.exMatGraph1`, `MixedAdjMatrix.exMatGraph1Vec`,
    `MixedAdjMatrix.card_sigma_exMatGraph1Vec`,
    `MixedAdjMatrix.weightedEdgeCount_exMatGraph1_matrixGraph`,
    `MixedAdjMatrix.undirEdgeCount_exMatGraph1_matrixGraph`,
    `MixedAdjMatrix.dirEdgeCount_exMatGraph1_matrixGraph`.
  - Section 1 open question (line 231): `SingleGraphAlgDegreeQuestion`,
    `exists_single_mixedGraph_algDegree_one`, `exists_single_mixedGraph_algDegree_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph ENNReal Topology

section MatrixAlgebraicity

namespace MixedAdjMatrix

private lemma pos_size_of_density_eq_one {r : ℕ} (B : MixedAdjMatrix r) {ρ : ℝ}
    (hdens : B.density ρ = 1) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp :
        Set.range (fun y : Convexity.StdSimplex ℝ (Fin 0) ↦ B.quadForm ρ y.weights) = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _⟩
      exact Fin.elim0 y.nonempty.some
    rw [B.density_def ρ, hemp, Real.sSup_empty] at hdens
    norm_num at hdens
  · exact hr

private lemma sum_quad_lt_one {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (hdiag : ∀ i, M i i = 0) (hle : ∀ i j, M i j ≤ 1)
    {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) :
    ∑ i : Fin r, ∑ j : Fin r, y i * M i j * y j < 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, 0 < y i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hall i]
  have hterm : ∀ i j : Fin r, y i * M i j * y j ≤ y i * 1 * y j := fun i j ↦ by
    linarith [mul_le_mul_of_nonneg_left (hle i j) (mul_nonneg (hy0 i) (hy0 j))]
  have hdiag_lt : y i₀ * M i₀ i₀ * y i₀ < y i₀ * 1 * y i₀ := by
    rw [hdiag i₀]; linarith [mul_pos hi₀ hi₀]
  have hlt := Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j)
    ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ ↦ hterm i₀ j)
      ⟨i₀, Finset.mem_univ _, hdiag_lt⟩⟩
  have hrhs : ∑ i : Fin r, ∑ j : Fin r, y i * 1 * y j = 1 := by
    simp_rw [mul_one, ← Finset.mul_sum, hysum, mul_one, hysum]
  linarith

private lemma undirQuadForm_lt_one_of_diag_zero {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) :
    B.undirQuadForm y < 1 := by
  have hq : B.undirQuadForm y = ∑ i : Fin r, ∑ j : Fin r, y i * (B.U i j : ℝ) * y j := by
    simp only [undirQuadForm_def, dotProduct, mulVec, map_apply, Finset.mul_sum, mul_assoc]
  rw [hq]
  exact sum_quad_lt_one (B.U.map Nat.cast) (fun i ↦ by simp [hdiag i])
    (fun i j ↦ by simpa using (by exact_mod_cast B.U_le_one i j : (B.U i j : ℝ) ≤ 1)) hy0 hysum

private lemma one_lt_of_density_eq_one_of_diag_zero {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) {ρ : ℝ} (hdens : B.density ρ = 1) : 1 < ρ := by
  have hr : 0 < r := B.pos_size_of_density_eq_one hdens
  by_contra hle; push Not at hle
  obtain ⟨y, hy0, hysum, hy⟩ := B.exists_quadForm_eq_density hr ρ
  rw [hdens] at hy
  have hq_le : B.quadForm ρ y ≤ B.quadForm 1 y := by
    rw [B.quadForm_eq_add ρ y, B.quadForm_eq_add 1 y, one_mul]
    nlinarith [B.dirQuadForm_nonneg hy0]
  have hq1_lt : B.quadForm 1 y < 1 := by
    rw [B.quadForm_eq_sum]
    exact sum_quad_lt_one (B.symWeightedMat 1) (fun i ↦ by simp [hdiag i])
      (fun i j ↦ B.symWeightedMat_le le_rfl i j) hy0 hysum
  linarith

private lemma exists_succAbove_det_ne_zero {r : ℕ} (C : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (hinj : ∀ v : Fin r → ℝ, C *ᵥ v = 0 → v = 0) :
    ∃ i₀ : Fin (r + 1), (C.submatrix (Fin.succAbove i₀) id).det ≠ 0 := by
  have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin Cᵀ) := by
    intro hf
    have hle := LinearMap.finrank_le_finrank_of_injective hf
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨w, hw0, hwne⟩ := hnot_inj
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (r + 1), w i₀ ≠ 0 := Function.ne_iff.mp hwne
  refine ⟨i₀, fun hdet ↦ ?_⟩
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsub : ∀ k : Fin r, (C *ᵥ v) (Fin.succAbove i₀ k) = 0 := fun k ↦ by
    have hk := congr_fun hv0 k
    simpa [mulVec, dotProduct, submatrix_apply] using hk
  have hdot : dotProduct w (C *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hw0' : Cᵀ *ᵥ w = 0 := hw0
    rw [hw0', zero_dotProduct]
  have hwi₀ : w i₀ * (C *ᵥ v) i₀ = 0 := by
    rw [dotProduct, Fin.sum_univ_succAbove _ i₀] at hdot
    have hrest : ∑ k : Fin r, w (Fin.succAbove i₀ k) * (C *ᵥ v) (Fin.succAbove i₀ k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hsub k, mul_zero]
    linarith
  have hCv_i₀ : (C *ᵥ v) i₀ = 0 := (mul_eq_zero.mp hwi₀).resolve_left hi₀
  have hCv : C *ᵥ v = 0 := by
    ext i
    by_cases hi : i = i₀
    · simpa [hi] using hCv_i₀
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact hsub k
  exact hvne (hinj v hCv)

private noncomputable def augPolyMat {r : ℕ} (B : MixedAdjMatrix r) :
    Matrix (Fin (r + 1)) (Fin r) (Polynomial ℤ) :=
  Matrix.of <| Fin.lastCases (fun _ ↦ 1)
    (fun i j ↦ Polynomial.C (2 * (B.U i j : ℤ)) +
      Polynomial.C ((B.D i j + B.D j i : ℕ) : ℤ) * Polynomial.X)

private def augRhs (r : ℕ) : Fin (r + 1) → ℤ :=
  Fin.lastCases 1 (fun _ ↦ 2)

private lemma augPolyMat_map_castSucc {r : ℕ} (B : MixedAdjMatrix r) (x : ℝ) (i j : Fin r) :
    (augPolyMat B).map (Polynomial.aeval x) (Fin.castSucc i) j = 2 * B.symWeightedMat x i j := by
  simp only [augPolyMat, map_apply, of_apply, Fin.lastCases_castSucc, map_add, map_mul,
    Polynomial.aeval_X, map_ofNat, map_natCast, Nat.cast_add, B.symWeightedMat_apply]
  ring

private lemma augPolyMat_map_last {r : ℕ} (B : MixedAdjMatrix r) (x : ℝ) (j : Fin r) :
    (augPolyMat B).map (Polynomial.aeval x) (Fin.last r) j = 1 := by
  simp [augPolyMat]

private lemma augPolyMat_map_mulVec_iff {r : ℕ} (B : MixedAdjMatrix r) (x : ℝ) (y : Fin r → ℝ) :
    (augPolyMat B).map (Polynomial.aeval x) *ᵥ y = (fun k ↦ (augRhs r k : ℝ)) ↔
      B.symWeightedMat x *ᵥ y = (fun _ ↦ 1) ∧ ∑ j, y j = 1 := by
  have hcast : ∀ i : Fin r,
      ((augPolyMat B).map (Polynomial.aeval x) *ᵥ y) (Fin.castSucc i) =
        2 * (B.symWeightedMat x *ᵥ y) i := fun i ↦ by
    simp only [mulVec, dotProduct, augPolyMat_map_castSucc, mul_assoc, Finset.mul_sum]
  have hlast : ((augPolyMat B).map (Polynomial.aeval x) *ᵥ y) (Fin.last r) = ∑ j, y j := by
    simp only [mulVec, dotProduct, augPolyMat_map_last, one_mul]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, ?_⟩
    · have hi := congr_fun h (Fin.castSucc i)
      rw [hcast i] at hi
      simp only [augRhs, Fin.lastCases_castSucc, Int.cast_ofNat] at hi
      linarith
    · have hl := congr_fun h (Fin.last r)
      rw [hlast] at hl
      simpa [augRhs] using hl
  · rintro ⟨hmat, hsum⟩
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [hlast]
      simpa [augRhs] using hsum
    · rw [hcast i, congr_fun hmat i]
      simp [augRhs]

/-- For a condensed zero-diagonal mixed adjacency matrix `B` with `B.density ρ = 1`, `ρ` is
algebraic over `ℤ`. -/
theorem isAlgebraic_int_of_isCondensed_of_density_eq_one {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) {ρ : ℝ} (hcond : B.IsCondensed ρ) (hdens : B.density ρ = 1) :
    IsAlgebraic ℤ ρ := by
  have hρ : 1 < ρ := B.one_lt_of_density_eq_one_of_diag_zero hdiag hdens
  let ystar : Fin r → ℝ := B.optVec ρ
  have hystar_pos : ∀ i, 0 < ystar i := B.optVec_pos hcond
  have hystar_sum : ∑ i, ystar i = 1 := B.sum_optVec hcond
  have hystar_eq : B.symWeightedMat ρ *ᵥ ystar = fun _ ↦ 1 := by
    rw [B.symWeightedMat_mulVec_optVec hcond, hdens]
  let Cpoly : Matrix (Fin (r + 1)) (Fin r) (Polynomial ℤ) := augPolyMat B
  let Creal : ℝ → Matrix (Fin (r + 1)) (Fin r) ℝ := fun x ↦ Cpoly.map (Polynomial.aeval x)
  have hC_ystar : Creal ρ *ᵥ ystar = fun k ↦ (augRhs r k : ℝ) :=
    (B.augPolyMat_map_mulVec_iff ρ ystar).mpr ⟨hystar_eq, hystar_sum⟩
  have hC_inj : ∀ v : Fin r → ℝ, Creal ρ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hadd : Creal ρ *ᵥ (ystar + v) = fun k ↦ (augRhs r k : ℝ) := by
      rw [Matrix.mulVec_add, hC_ystar, hv, add_zero]
    obtain ⟨hmat, hsum⟩ := (B.augPolyMat_map_mulVec_iff ρ (ystar + v)).mp hadd
    have heq : ystar + v = ystar :=
      B.eq_optVec_of_symWeightedMat_mulVec hcond hsum (by rwa [hdens])
    exact add_eq_left.mp heq
  obtain ⟨i₀, hdet_ρ⟩ := exists_succAbove_det_ne_zero (Creal ρ) hC_inj
  let Apoly : Matrix (Fin r) (Fin r) (Polynomial ℤ) := Cpoly.submatrix (Fin.succAbove i₀) id
  let Areal : ℝ → Matrix (Fin r) (Fin r) ℝ := fun x ↦ (Creal x).submatrix (Fin.succAbove i₀) id
  have hAmap : ∀ x : ℝ, Apoly.map (Polynomial.aeval x) = Areal x := fun _ ↦ rfl
  let Q : Polynomial ℤ := Apoly.det
  let bPoly : Fin (r + 1) → Polynomial ℤ := fun k ↦ Polynomial.C (augRhs r k)
  let bAPoly : Fin r → Polynomial ℤ := fun k ↦ bPoly (Fin.succAbove i₀ k)
  let Y : Fin r → Polynomial ℤ := Apoly.adjugate *ᵥ bAPoly
  let R : Fin (r + 1) → Polynomial ℤ := fun k ↦ (Cpoly *ᵥ Y) k - bPoly k * Q
  have hmap_mulVec : ∀ {m n : ℕ} (x : ℝ) (M : Matrix (Fin m) (Fin n) (Polynomial ℤ))
      (v : Fin n → Polynomial ℤ) (k : Fin m),
      Polynomial.aeval x ((M *ᵥ v) k) =
        (M.map (Polynomial.aeval x) *ᵥ fun j ↦ Polynomial.aeval x (v j)) k := by
    intro m n x M v k
    simp only [mulVec, dotProduct, map_sum, map_mul, map_apply]
  have hQ_eval : ∀ x : ℝ, Polynomial.aeval x Q = (Areal x).det := fun x ↦ by
    simpa only [Q, AlgHom.mapMatrix_apply, hAmap x] using (Polynomial.aeval x).map_det Apoly
  have hY_eval : ∀ x : ℝ, (fun j ↦ Polynomial.aeval x (Y j)) =
      (Areal x).adjugate *ᵥ (fun k ↦ (augRhs r (Fin.succAbove i₀ k) : ℝ)) := fun x ↦ by
    have hadj : Apoly.adjugate.map (Polynomial.aeval x) = (Areal x).adjugate := by
      simpa only [AlgHom.mapMatrix_apply, hAmap x] using (Polynomial.aeval x).map_adjugate Apoly
    ext j
    simp only [Y, hmap_mulVec, hadj, bAPoly, bPoly, eq_intCast, map_intCast]
  have hR_eval : ∀ (x : ℝ) (k : Fin (r + 1)),
      Polynomial.aeval x (R k) =
        (Creal x *ᵥ (fun j ↦ Polynomial.aeval x (Y j))) k -
          (augRhs r k : ℝ) * Polynomial.aeval x Q := fun x k ↦ by
    simp only [R, map_sub, map_mul, hmap_mulVec, Creal, bPoly, eq_intCast, map_intCast]
  have hY_ρ : (fun j ↦ Polynomial.aeval ρ (Y j)) = Polynomial.aeval ρ Q • ystar := by
    have hA_ystar : Areal ρ *ᵥ ystar = fun k ↦ (augRhs r (Fin.succAbove i₀ k) : ℝ) := by
      ext k
      have hk := congr_fun hC_ystar (Fin.succAbove i₀ k)
      simpa [Areal, mulVec, dotProduct, submatrix_apply] using hk
    rw [hY_eval ρ, ← hA_ystar, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, hQ_eval ρ]
  have hR_ρ : ∀ k : Fin (r + 1), Polynomial.aeval ρ (R k) = 0 := fun k ↦ by
    rw [hR_eval ρ k, hY_ρ, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      congr_fun hC_ystar k, mul_comm, sub_self]
  have hR_ne : ∃ k : Fin (r + 1), R k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hQ_ρ_ne : Polynomial.aeval ρ Q ≠ 0 := by rwa [hQ_eval ρ]
    have hcontQ : ContinuousAt (fun x : ℝ ↦ Polynomial.aeval x Q) ρ :=
      Q.continuous_aeval.continuousAt
    have hcontY : ∀ j : Fin r,
        ContinuousAt (fun x : ℝ ↦ Polynomial.aeval x (Y j) / Polynomial.aeval x Q) ρ := fun j ↦
      (Y j).continuous_aeval.continuousAt.div hcontQ hQ_ρ_ne
    have hdiv_ρ : ∀ j : Fin r,
        0 < Polynomial.aeval ρ (Y j) / Polynomial.aeval ρ Q := fun j ↦ by
      have hj := congr_fun hY_ρ j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [hj, mul_div_cancel_left₀ _ hQ_ρ_ne]
      exact hystar_pos j
    have hevQ : ∀ᶠ x in 𝓝 ρ, Polynomial.aeval x Q ≠ 0 := hcontQ.eventually_ne hQ_ρ_ne
    have hevY : ∀ᶠ x in 𝓝 ρ, ∀ j : Fin r,
        0 < Polynomial.aeval x (Y j) / Polynomial.aeval x Q :=
      eventually_all.mpr fun j ↦ (hcontY j).eventually (Ioi_mem_nhds (hdiv_ρ j))
    have hev : ∀ᶠ x in 𝓝 ρ, 1 < x ∧ Polynomial.aeval x Q ≠ 0 ∧
        ∀ j : Fin r, 0 < Polynomial.aeval x (Y j) / Polynomial.aeval x Q :=
      (eventually_gt_nhds hρ).and (hevQ.and hevY)
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := hev.exists_Ioo_subset
    let x : ℝ := (max l 1 + ρ) / 2
    have hmax_lt : max l 1 < ρ := max_lt hl hρ
    have hx_mem : x ∈ Ioo l u :=
      ⟨by dsimp only [x]; linarith [le_max_left l 1], by dsimp only [x]; linarith⟩
    have hx_lt : x < ρ := by dsimp only [x]; linarith
    obtain ⟨hx1, hxQ, hxy_pos⟩ := hlu hx_mem
    let yx : Fin r → ℝ := fun j ↦ Polynomial.aeval x (Y j) / Polynomial.aeval x Q
    have hYx_eq : (fun j ↦ Polynomial.aeval x (Y j)) = Polynomial.aeval x Q • yx := by
      ext j
      simp only [yx, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hxQ]
    have hCx : Creal x *ᵥ yx = fun k ↦ (augRhs r k : ℝ) := by
      ext k
      have hRk : Polynomial.aeval x (R k) = 0 := by rw [hall k, map_zero]
      rw [hR_eval x k, hYx_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        sub_eq_zero] at hRk
      exact mul_left_cancel₀ hxQ (by linarith)
    obtain ⟨hyx_eq, hyx_sum⟩ := (B.augPolyMat_map_mulVec_iff x yx).mp hCx
    have hyx_nonneg : ∀ j, 0 ≤ yx j := fun j ↦ (hxy_pos j).le
    have hqx : B.quadForm x yx = 1 := by
      rw [B.quadForm_eq_symWeightedMat, hyx_eq]
      simpa [dotProduct] using hyx_sum
    have hu_lt : B.undirQuadForm yx < 1 :=
      B.undirQuadForm_lt_one_of_diag_zero hdiag hyx_nonneg hyx_sum
    have hdir_pos : 0 < B.dirQuadForm yx := by
      rw [B.quadForm_eq_add x yx] at hqx
      nlinarith
    have hq_lt : B.quadForm x yx < B.quadForm ρ yx := by
      rw [B.quadForm_eq_add x yx, B.quadForm_eq_add ρ yx]
      nlinarith
    have hq_le : B.quadForm ρ yx ≤ 1 := by
      rw [← hdens]
      exact B.quadForm_le_density ρ hyx_nonneg hyx_sum
    linarith
  obtain ⟨k, hk_ne⟩ := hR_ne
  exact ⟨R k, hk_ne, hR_ρ k⟩

/-- For a condensed zero-diagonal mixed adjacency matrix `B` with `B.density ρ = 1`, `ρ` is
algebraic over `ℚ`. -/
theorem isAlgebraic_of_isCondensed_of_density_eq_one {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) {ρ : ℝ} (hcond : B.IsCondensed ρ) (hdens : B.density ρ = 1) :
    IsAlgebraic ℚ ρ :=
  (B.isAlgebraic_int_of_isCondensed_of_density_eq_one hdiag hcond hdens).extendScalars
    Int.cast_injective

/-- For any zero-diagonal mixed adjacency matrix `B` with `B.density ρ = 1`, `ρ` is algebraic
over `ℤ`. -/
theorem isAlgebraic_int_of_density_eq_one {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) {ρ : ℝ} (hdens : B.density ρ = 1) : IsAlgebraic ℤ ρ := by
  have hr : 0 < r := B.pos_size_of_density_eq_one hdens
  obtain ⟨s, f, _, hcond, hdens'⟩ := B.exists_condensed_principal_submatrix hr ρ
  exact (B.restrict f.toEmbedding).isAlgebraic_int_of_isCondensed_of_density_eq_one
    (fun i ↦ hdiag (f i)) hcond (hdens'.trans hdens)

/-- For any zero-diagonal mixed adjacency matrix `B` with `B.density ρ = 1`, `ρ` is algebraic
over `ℚ`. -/
theorem isAlgebraic_of_density_eq_one {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) {ρ : ℝ} (hdens : B.density ρ = 1) : IsAlgebraic ℚ ρ :=
  (B.isAlgebraic_int_of_density_eq_one hdiag hdens).extendScalars Int.cast_injective

/-- For any zero-diagonal mixed adjacency matrix `B` with at least one directed arc,
`B.matrixTheta.toReal` is algebraic over `ℤ`. -/
theorem isAlgebraic_int_matrixTheta_toReal {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) (hdir : ∃ i j, B.D i j = 2) :
    IsAlgebraic ℤ B.matrixTheta.toReal := by
  have hr : 0 < r := let ⟨i, _, _⟩ := hdir; Nat.zero_lt_of_lt i.isLt
  exact B.isAlgebraic_int_of_density_eq_one hdiag (B.density_matrixThetaReal_eq_one hr hdiag hdir).1

/-- For any zero-diagonal mixed adjacency matrix `B` with at least one directed arc,
`B.matrixTheta.toReal` is algebraic over `ℚ`. -/
theorem isAlgebraic_matrixTheta_toReal {r : ℕ} (B : MixedAdjMatrix r)
    (hdiag : ∀ i, B.U i i = 0) (hdir : ∃ i j, B.D i j = 2) :
    IsAlgebraic ℚ B.matrixTheta.toReal :=
  (B.isAlgebraic_int_matrixTheta_toReal hdiag hdir).extendScalars Int.cast_injective

/-- Active witness for matrix algebraicity: `dirEdgeTwo` is zero-diagonal, has a directed arc,
is condensed at `2` with density `1`, and has algebraic `matrixTheta.toReal` over `ℤ` and `ℚ`. -/
theorem isAlgebraic_witness_dirEdgeTwo :
    (∀ i, dirEdgeTwo.U i i = 0) ∧ (∃ i j, dirEdgeTwo.D i j = 2) ∧
      dirEdgeTwo.IsCondensed 2 ∧ dirEdgeTwo.density 2 = 1 ∧
      IsAlgebraic ℤ dirEdgeTwo.matrixTheta.toReal ∧
      IsAlgebraic ℚ dirEdgeTwo.matrixTheta.toReal := by
  have hdiag : ∀ i, dirEdgeTwo.U i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hdir : ∃ i j, dirEdgeTwo.D i j = 2 := ⟨0, 1, rfl⟩
  have hcond : dirEdgeTwo.IsCondensed 2 := isCondensed_dirEdgeTwo (by norm_num)
  have htheta : dirEdgeTwo.matrixTheta = 2 :=
    turanDensityCoeff_variational_witness_singleArcClique_three.2.2.2.2
  have hdens : dirEdgeTwo.density 2 = 1 := by
    have h := (dirEdgeTwo.density_matrixThetaReal_eq_one (by norm_num) hdiag hdir).1
    rwa [htheta, ENNReal.toReal_ofNat] at h
  exact ⟨hdiag, hdir, hcond, hdens,
    dirEdgeTwo.isAlgebraic_int_matrixTheta_toReal hdiag hdir,
    dirEdgeTwo.isAlgebraic_matrixTheta_toReal hdiag hdir⟩

end MixedAdjMatrix

end MatrixAlgebraicity

section FamilyAndGraphAlgebraicity

/-- For any indexed family `ℱ` with `familyTuranDensityCoeff ℱ ≠ ⊤` that either satisfies
`familyTuranDensityCoeff ℱ = 1` or admits a uniform size bound `R` on `ℱ`-free
complete-underlying zero-diagonal matrices with a directed arc, `familyTuranDensityCoeffReal ℱ` is
algebraic over `ℤ`. -/
theorem isAlgebraic_int_familyTuranDensityCoeffReal {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    (hbound : familyTuranDensityCoeff ℱ = 1 ∨
      ∃ R : ℕ, ∀ (r : ℕ) (A : MixedAdjMatrix r), A.IsFamilyFree ℱ → (∀ i, A.U i i = 0) →
        (∃ i j, A.D i j = 2) →
        (∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) → r ≤ R) :
    IsAlgebraic ℤ (familyTuranDensityCoeffReal ℱ) := by
  by_cases h1 : familyTuranDensityCoeff ℱ = 1
  · rw [familyTuranDensityCoeffReal_def, h1, ENNReal.toReal_one]
    exact isAlgebraic_one
  · obtain ⟨R, hR⟩ := hbound.resolve_left h1
    have hge1 : 1 ≤ familyTuranDensityCoeff ℱ := by
      rw [← ofReal_familyTuranDensityCoeffReal hfin, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_familyTuranDensityCoeffReal hfin)
    have hgt1 : 1 < familyTuranDensityCoeff ℱ := lt_of_le_of_ne hge1 (Ne.symm h1)
    obtain ⟨_, ⟨p, hp_mem, hp_dens, _, _⟩, _⟩ :=
      familyTuranDensityCoeff_variational hgt1 hfin R hR
    exact p.2.isAlgebraic_int_of_density_eq_one hp_mem.2.2.2.1 hp_dens

/-- For any indexed family `ℱ` with `familyTuranDensityCoeff ℱ ≠ ⊤` that either satisfies
`familyTuranDensityCoeff ℱ = 1` or admits a uniform size bound `R` on `ℱ`-free
complete-underlying zero-diagonal matrices with a directed arc, `familyTuranDensityCoeffReal ℱ` is
algebraic over `ℚ`. -/
theorem isAlgebraic_familyTuranDensityCoeffReal {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    (hbound : familyTuranDensityCoeff ℱ = 1 ∨
      ∃ R : ℕ, ∀ (r : ℕ) (A : MixedAdjMatrix r), A.IsFamilyFree ℱ → (∀ i, A.U i i = 0) →
        (∃ i j, A.D i j = 2) →
        (∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) → r ≤ R) :
    IsAlgebraic ℚ (familyTuranDensityCoeffReal ℱ) :=
  (isAlgebraic_int_familyTuranDensityCoeffReal hfin hbound).extendScalars Int.cast_injective

/-- If `familyTuranDensityCoeff ℱ ≠ ⊤` and some member `ℱ i₀` is finite and collapsible, then
`familyTuranDensityCoeffReal ℱ` is algebraic over `ℤ`. -/
theorem isAlgebraic_int_familyTuranDensityCoeffReal_of_collapsible {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {i₀ : ι} [Finite (U i₀)] (hcol : IsCollapsible (ℱ i₀)) :
    IsAlgebraic ℤ (familyTuranDensityCoeffReal ℱ) :=
  isAlgebraic_int_familyTuranDensityCoeffReal hfin <| Or.inr
    ⟨(headTailCollapse (ℱ i₀)).chromaticNumber.toNat - 1,
      fun _ _ hfree hdiag hdir hcomp ↦
        size_le_of_isFree_of_complete hcol (fun t ht ↦ hfree t ht i₀) hdiag hdir hcomp⟩

/-- If `familyTuranDensityCoeff ℱ ≠ ⊤` and some member `ℱ i₀` is finite and collapsible, then
`familyTuranDensityCoeffReal ℱ` is algebraic over `ℚ`. -/
theorem isAlgebraic_familyTuranDensityCoeffReal_of_collapsible {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {i₀ : ι} [Finite (U i₀)] (hcol : IsCollapsible (ℱ i₀)) :
    IsAlgebraic ℚ (familyTuranDensityCoeffReal ℱ) :=
  (isAlgebraic_int_familyTuranDensityCoeffReal_of_collapsible hfin hcol).extendScalars
    Int.cast_injective

/-- For every finite mixed graph `F` with `turanDensityCoeff F ≠ ⊤`, `turanDensityCoeffReal F`
is algebraic over `ℤ`. -/
theorem isAlgebraic_int_turanDensityCoeffReal {W : Type*} [Finite W] {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) : IsAlgebraic ℤ (turanDensityCoeffReal F) := by
  by_cases hcol : IsCollapsible F
  · simpa [familyTuranDensityCoeffReal_unit] using
      isAlgebraic_int_familyTuranDensityCoeffReal_of_collapsible
        (ℱ := fun _ : Unit ↦ F) (by simpa using hfin) (i₀ := ()) hcol
  · rw [isCollapsible_def, not_not] at hcol
    rw [turanDensityCoeffReal_def, turanDensityCoeff_eq_one_iff_isUncollapsible.mpr hcol,
      ENNReal.toReal_one]
    exact isAlgebraic_one

/-- For every finite mixed graph `F` with `turanDensityCoeff F ≠ ⊤`, `turanDensityCoeffReal F`
is algebraic over `ℚ`. -/
theorem isAlgebraic_turanDensityCoeffReal {W : Type*} [Finite W] {F : MixedGraph W}
    (hfin : turanDensityCoeff F ≠ ⊤) : IsAlgebraic ℚ (turanDensityCoeffReal F) :=
  (isAlgebraic_int_turanDensityCoeffReal hfin).extendScalars Int.cast_injective

/-- Non-vacuity witness for algebraicity of `turanDensityCoeffReal`: `singleArcClique 3` has
finite Turán density coefficient, which is algebraic over `ℤ` and over `ℚ`. -/
theorem isAlgebraic_turanDensityCoeffReal_witness_singleArcClique_three :
    turanDensityCoeff (singleArcClique 3) ≠ ⊤ ∧
      IsAlgebraic ℤ (turanDensityCoeffReal (singleArcClique 3)) ∧
      IsAlgebraic ℚ (turanDensityCoeffReal (singleArcClique 3)) := by
  have hfin : turanDensityCoeff (singleArcClique 3) ≠ ⊤ :=
    turanDensityCoeff_variational_witness_singleArcClique_three.2.2.1
  exact ⟨hfin, isAlgebraic_int_turanDensityCoeffReal hfin,
    isAlgebraic_turanDensityCoeffReal hfin⟩

end FamilyAndGraphAlgebraicity

section MatrixGraphExample

namespace MixedAdjMatrix

/-- The `3 × 3` mixed adjacency matrix with undirected part `U = [[0, 0, 0], [0, 0, 1], [0, 1, 1]]`
and directed part `D = [[0, 2, 0], [0, 0, 0], [0, 0, 0]]`. -/
def exMatGraph1 : MixedAdjMatrix 3 where
  U := Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
  D := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]

@[simp, grind =] theorem exMatGraph1_U (i j : Fin 3) :
    exMatGraph1.U i j =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0 := rfl

@[simp, grind =] theorem exMatGraph1_D (i j : Fin 3) :
    exMatGraph1.D i j = if i = 0 ∧ j = 1 then 2 else 0 := rfl

/-- The part-size allocation vector `(2, 2, 3)` associated with `exMatGraph1`. -/
def exMatGraph1Vec : Fin 3 → ℕ := ![2, 2, 3]

lemma exMatGraph1Vec_def : exMatGraph1Vec = ![2, 2, 3] := rfl

@[simp, grind =] theorem exMatGraph1Vec_zero : exMatGraph1Vec 0 = 2 := rfl
@[simp, grind =] theorem exMatGraph1Vec_one : exMatGraph1Vec 1 = 2 := rfl
@[simp, grind =] theorem exMatGraph1Vec_two : exMatGraph1Vec 2 = 3 := rfl

/-- The mixed matrix graph `exMatGraph1.matrixGraph exMatGraph1Vec` has `7` vertices. -/
theorem card_sigma_exMatGraph1Vec :
    Fintype.card (Σ i : Fin 3, Fin (exMatGraph1Vec i)) = 7 := by
  simp [Fintype.card_sigma, Fin.sum_univ_three]

/-- The mixed matrix graph `exMatGraph1.matrixGraph exMatGraph1Vec` has `ρ`-weighted edge count
`9 + 4 * ρ`. -/
theorem weightedEdgeCount_exMatGraph1_matrixGraph (ρ : ℝ) :
    weightedEdgeCount ρ (exMatGraph1.matrixGraph exMatGraph1Vec) = 9 + 4 * ρ := by
  rw [weightedEdgeCount_matrixGraph, quadForm_eq_sum]
  simp [Fin.sum_univ_three, symWeightedMat_apply]
  ring

/-- The mixed matrix graph `exMatGraph1.matrixGraph exMatGraph1Vec` has `9` undirected edges
(`2 * 3` between parts `1` and `2`, plus `Nat.choose 3 2` inside part `2`). -/
theorem undirEdgeCount_exMatGraph1_matrixGraph :
    (exMatGraph1.matrixGraph exMatGraph1Vec).undirEdgeCount = 9 := by
  have h := weightedEdgeCount_exMatGraph1_matrixGraph 0
  rw [weightedEdgeCount_def, zero_mul, add_zero, mul_zero, add_zero] at h
  exact_mod_cast h

/-- The mixed matrix graph `exMatGraph1.matrixGraph exMatGraph1Vec` has `4` directed edges
(`2 * 2` from part `0` to part `1`). -/
theorem dirEdgeCount_exMatGraph1_matrixGraph :
    (exMatGraph1.matrixGraph exMatGraph1Vec).dirEdgeCount = 4 := by
  have h := weightedEdgeCount_exMatGraph1_matrixGraph 1
  rw [weightedEdgeCount_def, undirEdgeCount_exMatGraph1_matrixGraph] at h
  have h' : ((exMatGraph1.matrixGraph exMatGraph1Vec).dirEdgeCount : ℝ) = (4 : ℕ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast h'

end MixedAdjMatrix

end MatrixGraphExample

section SingleGraphAlgDegreeOpenQuestion

/-- Open question asking whether every positive algebraic degree `k ≥ 1` arises as the degree over
`ℚ` of the finite Turán density coefficient of a single finite mixed graph. -/
def SingleGraphAlgDegreeQuestion : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (n : ℕ) (F : MixedGraph (Fin n)),
    turanDensityCoeff F ≠ ⊤ ∧ (minpoly ℚ (turanDensityCoeffReal F)).natDegree = k

lemma singleGraphAlgDegreeQuestion_def :
    SingleGraphAlgDegreeQuestion =
      ∀ k : ℕ, 1 ≤ k → ∃ (n : ℕ) (F : MixedGraph (Fin n)),
        turanDensityCoeff F ≠ ⊤ ∧ (minpoly ℚ (turanDensityCoeffReal F)).natDegree = k := rfl

@[simp, grind =] theorem singleGraphAlgDegreeQuestion_iff :
    SingleGraphAlgDegreeQuestion ↔
      ∀ k : ℕ, 1 ≤ k → ∃ (n : ℕ) (F : MixedGraph (Fin n)),
        turanDensityCoeff F ≠ ⊤ ∧ (minpoly ℚ (turanDensityCoeffReal F)).natDegree = k := .rfl

/-- Unconditional degree-`1` case: `singleArcClique 3` has finite Turán density coefficient `2`,
whose minimal polynomial over `ℚ` has degree `1`. -/
theorem exists_single_mixedGraph_algDegree_one :
    turanDensityCoeff (singleArcClique 3) ≠ ⊤ ∧
      (minpoly ℚ (turanDensityCoeffReal (singleArcClique 3))).natDegree = 1 := by
  have htheta : turanDensityCoeff (singleArcClique 3) = 2 := by
    rw [turanDensityCoeff_singleArcClique (by norm_num)]
    norm_num
  have hreal : turanDensityCoeffReal (singleArcClique 3) = 2 := by
    rw [turanDensityCoeffReal_def, htheta, ENNReal.toReal_ofNat]
  refine ⟨by rw [htheta]; exact ENNReal.ofNat_ne_top, ?_⟩
  rw [hreal]
  have hroot : Polynomial.aeval (2 : ℝ) (oddPolyDiff 0) = 0 := by
    rw [oddPolyDiff_zero]
    simp only [map_sub, Polynomial.aeval_X, map_ofNat]
    norm_num
  simpa using natDegree_minpoly_of_aeval_oddPolyDiff_eq_zero 0 hroot

/-- Unconditional degree-`2` case: `exIrrationalF` has finite Turán density coefficient
`1 + 1 / Real.sqrt 2`, whose minimal polynomial over `ℚ` has degree `2`. -/
theorem exists_single_mixedGraph_algDegree_two :
    turanDensityCoeff exIrrationalF ≠ ⊤ ∧
      (minpoly ℚ (turanDensityCoeffReal exIrrationalF)).natDegree = 2 := by
  refine ⟨by rw [turanDensityCoeff_exIrrationalF]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [turanDensityCoeffReal_exIrrationalF]
  have hroot : Polynomial.aeval (1 + 1 / Real.sqrt 2) (evenPolyDiff 1) = 0 := by
    rw [evenPolyDiff_one]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]
    linarith
  simpa using natDegree_minpoly_of_aeval_evenPolyDiff_eq_zero (k := 1) le_rfl hroot

end SingleGraphAlgDegreeOpenQuestion

end Papers.arxiv_2210_12888
