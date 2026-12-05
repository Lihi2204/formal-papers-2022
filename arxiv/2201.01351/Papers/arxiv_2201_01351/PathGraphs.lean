module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Młotkowski, "Quadratic embedding
   constants of path graphs", arXiv:2201.01351, https://arxiv.org/abs/2201.01351, DOI:
   https://doi.org/10.1016/j.laa.2022.02.037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.DependencyGraph
public import Papers.arxiv_2201_01351.DistanceSpectrum
public import Papers.arxiv_2201_01351.Matrices

/-!
# Quadratic Embedding Constants of Finite and Infinite Path Graphs

Complete formalization using standard Lean axioms of the Młotkowski–Obata matrix reduction, the
exact quadratic embedding constant and second-eigenvalue comparison for
finite path graphs, the Ruzieh–Powers piecewise formula for
$\lambda_2(P_n)$, the quadratic embedding constants of the infinite path graphs on $\mathbb{N}$
and $\mathbb{Z}$, and the attainment of $\mathrm{QEC}(P_n)$ at the explicit trigonometric vector
$\mathbf{x}_n$ from Wojciech Młotkowski, *Quadratic embedding constants of path graphs*
(`arXiv:2201.01351`, `qecforpathscorrectedtry.tex`,
lines 83–123 and 540–634).

## Main declarations

* **Młotkowski–Obata matrix reduction (`Papers.arxiv_2201_01351`)**:
  `two_smul_minShiftDiag_div_two_apply_one_based`,
  `sum_dist_pathGraph_mul_eq_neg_two_mul_sum_min`,
  `sub_sum_dist_pathGraph_eq_dotProduct_two_smul_minShiftDiag`,
  `quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul`,
  `quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef`,
  `isLeast_posSemidef_two_smul_minShiftDiag_pathGraph`,
  `isLeast_posSemidef_minShiftDiag_pathGraph`.
* **Finite path graphs (`Papers.arxiv_2201_01351`)**:
  `quadraticEmbeddingConstant_pathGraph`, `erealQuadraticEmbeddingConstant_pathGraph`,
  `quadraticEmbeddingConstant_pathGraph_lt_neg_half`,
  `quadraticEmbeddingConstant_pathGraph_le_neg_half`,
  `quadraticEmbeddingConstant_pathGraph_strictMono`,
  `quadraticEmbeddingConstant_pathGraph_mono`,
  `tendsto_quadraticEmbeddingConstant_pathGraph`,
  `isConditionallyNegDef_distanceMatrix_pathGraph`,
  `exists_hilbert_embedding_pathGraph`.
* **Infinite path graphs on `ℕ` and `ℤ` (`Papers.arxiv_2201_01351`)**:
  `natLineGraph_eq_hasse`, `intLineGraph_eq_hasse`, `dist_natLineGraph`, `dist_intLineGraph`,
  `dist_natLineGraph_val`, `dist_intLineGraph_natCast`, `dist_intLineGraph_add_val`,
  `distQuadForm_intLineGraph_lt_neg_half`, `distQuadForm_natLineGraph_lt_neg_half`,
  `bddAbove_qecSet_intLineGraph`, `bddAbove_qecSet_natLineGraph`,
  `quadraticEmbeddingConstant_natLineGraph`, `quadraticEmbeddingConstant_intLineGraph`,
  `erealQuadraticEmbeddingConstant_natLineGraph`, `erealQuadraticEmbeddingConstant_intLineGraph`,
  `quadraticEmbeddingConstant_hasse_nat`, `quadraticEmbeddingConstant_hasse_int`,
  `erealQuadraticEmbeddingConstant_hasse_nat`, `erealQuadraticEmbeddingConstant_hasse_int`,
  `not_exists_mem_zeroOneFinsupp_distQuadForm_eq_natLineGraph`,
  `not_exists_mem_zeroOneFinsupp_distQuadForm_eq_intLineGraph`,
  `isConditionallyNegDef_distanceMatrix_natLineGraph`,
  `isConditionallyNegDef_distanceMatrix_intLineGraph`,
  `exists_hilbert_embedding_natLineGraph`, `exists_hilbert_embedding_intLineGraph`.
* **Second distance eigenvalue comparison & explicit maximizer (`Papers.arxiv_2201_01351`)**:
  `distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_of_even`,
  `distEigenvalues_one_pathGraph_of_even`,
  `distEigenvalues_one_pathGraph_lt_quadraticEmbeddingConstant_of_odd`,
  `distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_iff_even`,
  `distEigenvalues_one_pathGraph`,
  `distQuadForm_normedPathQecMaximizer_eq_quadraticEmbeddingConstant`,
  `distanceMatrix_mulVec_pathQecMaximizer_eq_distEigenvalues_one_of_even`.

## Source correspondence

Corresponds to Sections 1 and 4 of `qecforpathscorrectedtry.tex`:
* Lines 83–96 ($\lambda_2(P_n)$ formula): `distEigenvalues_one_pathGraph_of_even`,
  `distEigenvalues_one_pathGraph_of_odd`, `distEigenvalues_one_pathGraph`.
*  (lines 98–104 & 548–550):
  `two_smul_minShiftDiag_div_two_apply_one_based`,
  `sum_dist_pathGraph_mul_eq_neg_two_mul_sum_min`,
  `sub_sum_dist_pathGraph_eq_dotProduct_two_smul_minShiftDiag`,
  `quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul`,
  `quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef`,
  `isLeast_posSemidef_two_smul_minShiftDiag_pathGraph`,
  `isLeast_posSemidef_minShiftDiag_pathGraph`.
*  (lines 104, 108–115, 547–551):
  `quadraticEmbeddingConstant_pathGraph`, `erealQuadraticEmbeddingConstant_pathGraph`,
  `quadraticEmbeddingConstant_pathGraph_lt_neg_half`,
  `quadraticEmbeddingConstant_pathGraph_le_neg_half`,
  `quadraticEmbeddingConstant_pathGraph_strictMono`,
  `tendsto_quadraticEmbeddingConstant_pathGraph`,
  `isConditionallyNegDef_distanceMatrix_pathGraph`,
  `exists_hilbert_embedding_pathGraph`,
  `distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_of_even`,
  `distEigenvalues_one_pathGraph_lt_quadraticEmbeddingConstant_of_odd`,
  `distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_iff_even`.
* Lines 117–123 ($\mathrm{QEC}(\mathbb{N}) = \mathrm{QEC}(\mathbb{Z}) = -1/2$):
  `natLineGraph_eq_hasse`, `intLineGraph_eq_hasse`, `dist_natLineGraph`, `dist_intLineGraph`,
  `distQuadForm_intLineGraph_lt_neg_half`, `distQuadForm_natLineGraph_lt_neg_half`,
  `quadraticEmbeddingConstant_natLineGraph`, `quadraticEmbeddingConstant_intLineGraph`,
  `erealQuadraticEmbeddingConstant_natLineGraph`, `erealQuadraticEmbeddingConstant_intLineGraph`,
  `quadraticEmbeddingConstant_hasse_nat`, `quadraticEmbeddingConstant_hasse_int`,
  `erealQuadraticEmbeddingConstant_hasse_nat`, `erealQuadraticEmbeddingConstant_hasse_int`,
  `isConditionallyNegDef_distanceMatrix_natLineGraph`,
  `isConditionallyNegDef_distanceMatrix_intLineGraph`,
  `exists_hilbert_embedding_natLineGraph`, `exists_hilbert_embedding_intLineGraph`.
*  (lines 553–561):
  `distQuadForm_normedPathQecMaximizer_eq_quadraticEmbeddingConstant`,
  `distanceMatrix_mulVec_pathQecMaximizer_eq_distEigenvalues_one_of_even`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

open SimpleGraph

namespace Papers.arxiv_2201_01351

/-! ### 1. Młotkowski–Obata Matrix Reduction for Finite Path Graphs -/

section MatrixReduction

/-- One-based entry formula for `2 • minShiftDiag m (t / 2) (t / 2)`, matching the matrix
`[2 min{i, j} + t + t δ_{i,j}]_{i,j=1}^m`. -/
theorem two_smul_minShiftDiag_div_two_apply_one_based (m : ℕ) (t : ℝ) (i j : Fin m) :
    ((2 : ℝ) • minShiftDiag m (t / 2) (t / 2)) i j =
      2 * (min (i.val + 1) (j.val + 1) : ℝ) + t + if i = j then t else 0 := by
  rw [Matrix.smul_apply, smul_eq_mul, minShiftDiag_apply_one_based]
  push_cast
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring

private lemma sum_fin_eq_zero_add_succ {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    ∑ k : Fin n, g k = g ⟨0, hn⟩ + ∑ i : Fin (n - 1), g ⟨i.val + 1, by omega⟩ := by
  have hm : (n - 1) + 1 = n := by omega
  rw [← Fintype.sum_equiv (finCongr hm) (g ∘ finCongr hm) g (fun _ ↦ rfl), Fin.sum_univ_succ]
  rfl

private lemma sum_sq_eq_of_sum_eq_zero_fin {n : ℕ} (hn : 1 ≤ n) {f : Fin n → ℝ}
    (hf : ∑ k : Fin n, f k = 0) :
    ∑ k : Fin n, f k ^ 2 =
      (∑ i : Fin (n - 1), f ⟨i.val + 1, by omega⟩) ^ 2 +
        ∑ i : Fin (n - 1), f ⟨i.val + 1, by omega⟩ ^ 2 := by
  have hf0 : f ⟨0, hn⟩ = -∑ i : Fin (n - 1), f ⟨i.val + 1, by omega⟩ := by
    linarith [sum_fin_eq_zero_add_succ hn f]
  rw [sum_fin_eq_zero_add_succ hn (fun k ↦ f k ^ 2), hf0, neg_sq]

private lemma dist_pathGraph_zero_succ {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (((pathGraph n).dist ⟨0, hn⟩ ⟨i.val + 1, by omega⟩ : ℕ) : ℝ) =
      ((i.val + 1 : ℕ) : ℝ) := by
  rw [dist_pathGraph]
  have hnat : Int.natAbs ((0 : ℤ) - ((i.val + 1 : ℕ) : ℤ)) = i.val + 1 := by omega
  exact_mod_cast hnat

private lemma dist_pathGraph_succ_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (((pathGraph n).dist ⟨i.val + 1, by omega⟩ ⟨0, hn⟩ : ℕ) : ℝ) =
      ((i.val + 1 : ℕ) : ℝ) := by
  rw [dist_comm]
  exact dist_pathGraph_zero_succ hn i

private lemma dist_pathGraph_succ_sub {n : ℕ} (i j : Fin (n - 1)) :
    (((pathGraph n).dist ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℕ) : ℝ) -
        ((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) =
      -2 * (min (i.val + 1) (j.val + 1) : ℝ) := by
  rw [dist_pathGraph]
  have hint : (((((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)).natAbs : ℕ) : ℤ) -
        ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) =
      -2 * ((min (i.val + 1) (j.val + 1) : ℕ) : ℤ) := by omega
  exact_mod_cast hint

/-- For `1 ≤ n` and any zero-sum function `f : Fin n → ℝ`, the distance quadratic form of
`pathGraph n` at `f` equals `-2 * ∑ i, ∑ j, min (i + 1) (j + 1) * f (i + 1) * f (j + 1)`. -/
theorem sum_dist_pathGraph_mul_eq_neg_two_mul_sum_min {n : ℕ} (hn : 1 ≤ n) {f : Fin n → ℝ}
    (hf : ∑ k : Fin n, f k = 0) :
    ∑ a : Fin n, ∑ b : Fin n, ((pathGraph n).dist a b : ℝ) * f a * f b =
      -2 * ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        (min (i.val + 1) (j.val + 1) : ℝ) *
          f ⟨i.val + 1, by omega⟩ * f ⟨j.val + 1, by omega⟩ := by
  set u : Fin (n - 1) → ℝ := fun i ↦ f ⟨i.val + 1, by omega⟩
  set S : ℝ := ∑ i : Fin (n - 1), u i
  have hf0 : f ⟨0, hn⟩ = -S := by linarith [sum_fin_eq_zero_add_succ hn f]
  rw [sum_fin_eq_zero_add_succ hn]
  rw [sum_fin_eq_zero_add_succ hn (fun b ↦ ((pathGraph n).dist ⟨0, hn⟩ b : ℝ) * f ⟨0, hn⟩ * f b)]
  have h00 : ((pathGraph n).dist ⟨0, hn⟩ ⟨0, hn⟩ : ℝ) * f ⟨0, hn⟩ * f ⟨0, hn⟩ = 0 := by simp
  have h0j : (∑ j : Fin (n - 1),
        ((pathGraph n).dist ⟨0, hn⟩ ⟨j.val + 1, by omega⟩ : ℝ) * f ⟨0, hn⟩ * u j) =
      -∑ i : Fin (n - 1), ∑ j : Fin (n - 1), ((j.val + 1 : ℕ) : ℝ) * u i * u j := by
    have h1 : (∑ j : Fin (n - 1),
          ((pathGraph n).dist ⟨0, hn⟩ ⟨j.val + 1, by omega⟩ : ℝ) * f ⟨0, hn⟩ * u j) =
        -(S * ∑ j : Fin (n - 1), ((j.val + 1 : ℕ) : ℝ) * u j) :=
      calc (∑ j : Fin (n - 1),
            ((pathGraph n).dist ⟨0, hn⟩ ⟨j.val + 1, by omega⟩ : ℝ) * f ⟨0, hn⟩ * u j)
          = ∑ j : Fin (n - 1), -(S * (((j.val + 1 : ℕ) : ℝ) * u j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hf0, dist_pathGraph_zero_succ hn j]
            ring
        _ = -(S * ∑ j : Fin (n - 1), ((j.val + 1 : ℕ) : ℝ) * u j) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [h1]
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hi_split : (∑ i : Fin (n - 1), ∑ b : Fin n,
        ((pathGraph n).dist ⟨i.val + 1, by omega⟩ b : ℝ) * u i * f b) =
      (-∑ i : Fin (n - 1), ∑ j : Fin (n - 1), ((i.val + 1 : ℕ) : ℝ) * u i * u j) +
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          ((pathGraph n).dist ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℝ) * u i * u j := by
    have hinner : ∀ i : Fin (n - 1),
        (∑ b : Fin n, ((pathGraph n).dist ⟨i.val + 1, by omega⟩ b : ℝ) * u i * f b) =
          -(((i.val + 1 : ℕ) : ℝ) * u i * S) +
            ∑ j : Fin (n - 1),
              ((pathGraph n).dist ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℝ) * u i * u j := by
      intro i
      rw [sum_fin_eq_zero_add_succ hn, dist_pathGraph_succ_zero hn i, hf0]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 2
    simp only [S, Finset.mul_sum]
  rw [h00, zero_add, h0j, hi_split, ← add_assoc, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff := dist_pathGraph_succ_sub (n := n) i j
  linarith [show (((pathGraph n).dist ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℝ) -
      ((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * (u i * u j) =
    (-2 * (min (i.val + 1) (j.val + 1) : ℝ)) * (u i * u j) by rw [hdiff]]

/-- Algebraic Młotkowski–Obata quadratic-form identity: for `1 ≤ n` and any zero-sum `f : Fin n → ℝ`
with tail `u i = f (i + 1)`, `t * ∑ k, f k ^ 2 - ∑ a, ∑ b, d(a, b) f a f b` equals the quadratic
form of `2 • minShiftDiag (n - 1) (t / 2) (t / 2)` evaluated at `u`. -/
theorem sub_sum_dist_pathGraph_eq_dotProduct_two_smul_minShiftDiag {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {f : Fin n → ℝ} (hf : ∑ k : Fin n, f k = 0) :
    t * (∑ k : Fin n, f k ^ 2) -
        ∑ a : Fin n, ∑ b : Fin n, ((pathGraph n).dist a b : ℝ) * f a * f b =
      (fun i : Fin (n - 1) ↦ f ⟨i.val + 1, by omega⟩) ⬝ᵥ
        (((2 : ℝ) • minShiftDiag (n - 1) (t / 2) (t / 2)) *ᵥ
          fun i : Fin (n - 1) ↦ f ⟨i.val + 1, by omega⟩) := by
  set u : Fin (n - 1) → ℝ := fun i ↦ f ⟨i.val + 1, by omega⟩
  rw [sum_sq_eq_of_sum_eq_zero_fin hn hf, sum_dist_pathGraph_mul_eq_neg_two_mul_sum_min hn hf]
  have hsq1 : (∑ i : Fin (n - 1), u i) ^ 2 =
      ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), u i * u j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hsq2 : ∑ i : Fin (n - 1), u i ^ 2 =
      ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), (if i = j then (1 : ℝ) else 0) * u i * u j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hite : ∑ j : Fin (n - 1), (if i = j then (1 : ℝ) else 0) * u i * u j =
        ∑ j : Fin (n - 1), if j = i then u i ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · subst hij; simp [sq]
      · have hji : i ≠ j := Ne.symm hij
        simp [hij, hji]
    rw [hite, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hrhs : u ⬝ᵥ (((2 : ℝ) • minShiftDiag (n - 1) (t / 2) (t / 2)) *ᵥ u) =
      ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        (2 * (min (i.val + 1) (j.val + 1) : ℝ) + t + if i = j then t else 0) * u i * u j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [two_smul_minShiftDiag_div_two_apply_one_based]
    ring
  rw [hrhs, hsq1, hsq2, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hcomb :
      t * (∑ i : Fin (n - 1), ∑ j : Fin (n - 1), u i * u j) =
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), t * (u i * u j) := by
    simp_rw [Finset.mul_sum]
  have hcomb2 :
      t * (∑ i : Fin (n - 1), ∑ j : Fin (n - 1), (if i = j then (1 : ℝ) else 0) * u i * u j) =
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), t * ((if i = j then (1 : ℝ) else 0) * u i * u j) := by
    simp_rw [Finset.mul_sum]
  have hcomb3 :
      -2 * (∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          (min (i.val + 1) (j.val + 1) : ℝ) * u i * u j) =
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
          -2 * ((min (i.val + 1) (j.val + 1) : ℝ) * u i * u j) := by
    simp_rw [Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hcomb, hcomb2, hcomb3, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring

private lemma isHermitian_two_smul_minShiftDiag {m : ℕ} {s t : ℝ} :
    ((2 : ℝ) • minShiftDiag m s t).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial]
  rw [(isSymm_minShiftDiag m s t).apply]

/-- For `2 ≤ n` and `t : ℝ`, `quadraticEmbeddingConstant (pathGraph n) ≤ t` if and only if
`2 • minShiftDiag (n - 1) (t / 2) (t / 2)` is positive semidefinite. -/
theorem quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul {n : ℕ} (hn : 2 ≤ n)
    (t : ℝ) :
    quadraticEmbeddingConstant (pathGraph n) ≤ t ↔
      ((2 : ℝ) • minShiftDiag (n - 1) (t / 2) (t / 2)).PosSemidef := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hn1 : 1 ≤ n := by omega
  rw [quadraticEmbeddingConstant_le_iff_forall_sum_eq_zero (pathGraph n)]
  set M := (2 : ℝ) • minShiftDiag (n - 1) (t / 2) (t / 2)
  refine ⟨fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_two_smul_minShiftDiag
    fun u ↦ ?_, fun hM f hf ↦ ?_⟩
  · have hm : (n - 1) + 1 = n := by omega
    let f : Fin n → ℝ := Fin.cons (-∑ i : Fin (n - 1), u i) u ∘ finCongr hm.symm
    have hf0_val : f ⟨0, hn1⟩ = -∑ i : Fin (n - 1), u i := rfl
    have hfi_val : ∀ i : Fin (n - 1), f ⟨i.val + 1, by omega⟩ = u i := fun _ ↦ rfl
    have htail : (fun i : Fin (n - 1) ↦ f ⟨i.val + 1, by omega⟩) = u := funext hfi_val
    have hf_sum : ∑ k : Fin n, f k = 0 := by
      rw [sum_fin_eq_zero_add_succ hn1 f, hf0_val]
      simp only [hfi_val, neg_add_cancel]
    have hle := sub_nonneg.mpr (h f hf_sum)
    rw [sub_sum_dist_pathGraph_eq_dotProduct_two_smul_minShiftDiag hn1 t hf_sum, htail] at hle
    simpa only [star_trivial] using hle
  · have hnonneg := hM.dotProduct_mulVec_nonneg (fun i : Fin (n - 1) ↦ f ⟨i.val + 1, by omega⟩)
    simp only [star_trivial] at hnonneg
    rw [← sub_sum_dist_pathGraph_eq_dotProduct_two_smul_minShiftDiag hn1 t hf] at hnonneg
    exact sub_nonneg.mp hnonneg

/-- For `2 ≤ n` and `t : ℝ`, `quadraticEmbeddingConstant (pathGraph n) ≤ t` if and only if
`minShiftDiag (n - 1) (t / 2) (t / 2)` is positive semidefinite. -/
theorem quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    quadraticEmbeddingConstant (pathGraph n) ≤ t ↔
      (minShiftDiag (n - 1) (t / 2) (t / 2)).PosSemidef := by
  rw [quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul hn t]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by norm_num : (0 : ℝ) ≤ 2)⟩
  have hhalf := h.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hhalf

/-- **Młotkowski–Obata threshold characterization**: for `2 ≤ n`, `QEC(P_n)` is the least real `t`
for which `2 • minShiftDiag (n - 1) (t / 2) (t / 2)` is positive semidefinite. -/
theorem isLeast_posSemidef_two_smul_minShiftDiag_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {t : ℝ | ((2 : ℝ) • minShiftDiag (n - 1) (t / 2) (t / 2)).PosSemidef}
      (quadraticEmbeddingConstant (pathGraph n)) :=
  ⟨(quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul hn _).mp le_rfl,
    fun t ht ↦ (quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef_two_smul hn t).mpr ht⟩

/-- **Młotkowski–Obata threshold characterization (unscaled)**: for `2 ≤ n`, `QEC(P_n)` is the
least real `t` for which `minShiftDiag (n - 1) (t / 2) (t / 2)` is positive semidefinite. -/
theorem isLeast_posSemidef_minShiftDiag_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {t : ℝ | (minShiftDiag (n - 1) (t / 2) (t / 2)).PosSemidef}
      (quadraticEmbeddingConstant (pathGraph n)) :=
  ⟨(quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef hn _).mp le_rfl,
    fun t ht ↦ (quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef hn t).mpr ht⟩

end MatrixReduction

/-! ### 2. Exact Quadratic Embedding Constant of Finite Path Graphs -/

section FinitePathGraphs

/-- **Młotkowski's theorem on finite path graphs**: for every `n ≥ 2`,
`quadraticEmbeddingConstant (pathGraph n) = -1 / (1 + cos (π / n))`. -/
theorem quadraticEmbeddingConstant_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    quadraticEmbeddingConstant (pathGraph n) = -1 / (1 + Real.cos (Real.pi / (n : ℝ))) := by
  have hm : 1 ≤ n - 1 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hiff : ∀ t : ℝ, quadraticEmbeddingConstant (pathGraph n) ≤ t ↔
      -1 / (1 + Real.cos (Real.pi / (n : ℝ))) ≤ t := by
    intro t
    rw [quadraticEmbeddingConstant_pathGraph_le_iff_posSemidef hn t,
      posSemidef_minShiftDiag_same_iff hm (t / 2), hcast]
    have hdiv : -1 / (2 + 2 * Real.cos (Real.pi / (n : ℝ))) =
        (-1 / (1 + Real.cos (Real.pi / (n : ℝ)))) / 2 := by
      rw [div_div]
      congr 1
      ring
    rw [hdiv, div_le_div_iff_of_pos_right two_pos]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Extended-real formulation of `quadraticEmbeddingConstant_pathGraph`: for `2 ≤ n`,
`erealQuadraticEmbeddingConstant (pathGraph n) = (-1 / (1 + cos (π / n)) : EReal)`. -/
theorem erealQuadraticEmbeddingConstant_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    erealQuadraticEmbeddingConstant (pathGraph n) =
      ((-1 / (1 + Real.cos (Real.pi / (n : ℝ))) : ℝ) : EReal) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [← coe_quadraticEmbeddingConstant_eq (bddAbove_qecSet_of_fintype (pathGraph n)),
    quadraticEmbeddingConstant_pathGraph hn]

private lemma pi_div_nat_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi ∧ 0 < Real.pi / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hle : Real.pi / (n : ℝ) ≤ Real.pi := by
    calc Real.pi / (n : ℝ) ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le two_pos hn2
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  exact ⟨⟨hpos.le, hle⟩, hpos⟩

private lemma one_add_cos_pi_div_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ 1 + Real.cos (Real.pi / (n : ℝ)) ∧ 1 + Real.cos (Real.pi / (n : ℝ)) < 2 := by
  obtain ⟨hmem, hpos⟩ := pi_div_nat_mem_Icc hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle_half : Real.pi / (n : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hn2
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hpos], hle_half⟩
  have hcos_lt_one : Real.cos (Real.pi / (n : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hmem hpos
  exact ⟨by linarith, by linarith⟩

/-- Strict Młotkowski–Obata upper bound: for every `n ≥ 2`,
`quadraticEmbeddingConstant (pathGraph n) < -1 / 2`. -/
theorem quadraticEmbeddingConstant_pathGraph_lt_neg_half {n : ℕ} (hn : 2 ≤ n) :
    quadraticEmbeddingConstant (pathGraph n) < -1 / 2 := by
  rw [quadraticEmbeddingConstant_pathGraph hn]
  obtain ⟨hge1, hlt2⟩ := one_add_cos_pi_div_bounds hn
  have hd : 0 < 1 + Real.cos (Real.pi / (n : ℝ)) := by linarith
  rw [div_lt_div_iff₀ hd two_pos]
  linarith

/-- Non-strict Młotkowski–Obata upper bound: for every `n ≥ 2`,
`quadraticEmbeddingConstant (pathGraph n) ≤ -1 / 2`. -/
theorem quadraticEmbeddingConstant_pathGraph_le_neg_half {n : ℕ} (hn : 2 ≤ n) :
    quadraticEmbeddingConstant (pathGraph n) ≤ -1 / 2 :=
  (quadraticEmbeddingConstant_pathGraph_lt_neg_half hn).le

/-- Strict monotonicity of `QEC(P_n)` for `2 ≤ m < n`:
`quadraticEmbeddingConstant (pathGraph m) < quadraticEmbeddingConstant (pathGraph n)`. -/
theorem quadraticEmbeddingConstant_pathGraph_strictMono {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    quadraticEmbeddingConstant (pathGraph m) < quadraticEmbeddingConstant (pathGraph n) := by
  have hn : 2 ≤ n := by omega
  rw [quadraticEmbeddingConstant_pathGraph hm, quadraticEmbeddingConstant_pathGraph hn]
  obtain ⟨hmem_m, _⟩ := pi_div_nat_mem_Icc hm
  obtain ⟨hmem_n, _⟩ := pi_div_nat_mem_Icc hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmn_real : (m : ℝ) < n := by exact_mod_cast hmn
  have hangle : Real.pi / (n : ℝ) < Real.pi / (m : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos hm_pos hmn_real
  have hcos : Real.cos (Real.pi / (m : ℝ)) < Real.cos (Real.pi / (n : ℝ)) :=
    Real.strictAntiOn_cos hmem_n hmem_m hangle
  have hdm : 0 < 1 + Real.cos (Real.pi / (m : ℝ)) := by
    linarith [(one_add_cos_pi_div_bounds hm).1]
  have hdn : 0 < 1 + Real.cos (Real.pi / (n : ℝ)) := by
    linarith [(one_add_cos_pi_div_bounds hn).1]
  rw [div_lt_div_iff₀ hdm hdn]
  linarith

/-- Monotonicity of `QEC(P_n)` for `2 ≤ m ≤ n`:
`quadraticEmbeddingConstant (pathGraph m) ≤ quadraticEmbeddingConstant (pathGraph n)`. -/
theorem quadraticEmbeddingConstant_pathGraph_mono {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    quadraticEmbeddingConstant (pathGraph m) ≤ quadraticEmbeddingConstant (pathGraph n) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (quadraticEmbeddingConstant_pathGraph_strictMono hm hlt).le

/-- As `n → ∞`, `quadraticEmbeddingConstant (pathGraph n)` converges to `-1 / 2`. -/
theorem tendsto_quadraticEmbeddingConstant_pathGraph :
    Filter.Tendsto (fun n : ℕ ↦ quadraticEmbeddingConstant (pathGraph n))
      Filter.atTop (nhds (-1 / 2)) := by
  have htend_angle : Filter.Tendsto (fun n : ℕ ↦ Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_cos : Filter.Tendsto (fun n : ℕ ↦ Real.cos (Real.pi / (n : ℝ)))
      Filter.atTop (nhds (Real.cos 0)) :=
    (Real.continuous_cos.tendsto 0).comp htend_angle
  rw [Real.cos_zero] at htend_cos
  have htend_den : Filter.Tendsto (fun n : ℕ ↦ 1 + Real.cos (Real.pi / (n : ℝ)))
      Filter.atTop (nhds (1 + 1)) :=
    tendsto_const_nhds.add htend_cos
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at htend_den
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ -1 / (1 + Real.cos (Real.pi / (n : ℝ))))
      Filter.atTop (nhds (-1 / 2)) :=
    tendsto_const_nhds.div htend_den (by norm_num)
  exact htend_rhs.congr'
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (quadraticEmbeddingConstant_pathGraph hn).symm⟩)

/-- For every `n : ℕ` (including `n = 0, 1`), the real distance matrix of `pathGraph n` is
conditionally negative definite. -/
theorem isConditionallyNegDef_distanceMatrix_pathGraph (n : ℕ) :
    TauCeti.IsConditionallyNegDef ((pathGraph n).distanceMatrix ℝ) := by
  rcases lt_or_ge n 2 with hn | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos
      (pathGraph n), erealQuadraticEmbeddingConstant_eq_bot_of_subsingleton (pathGraph n)]
    exact bot_le
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    rw [isConditionallyNegDef_distanceMatrix_iff_nonpos_of_fintype (pathGraph n)]
    exact (quadraticEmbeddingConstant_pathGraph_le_neg_half hn).trans (by norm_num)

/-- Every finite path graph `pathGraph n` (`n : ℕ`) admits an isometric quadratic embedding into a
real Hilbert space. -/
theorem exists_hilbert_embedding_pathGraph (n : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : Fin n → H), ∀ x y : Fin n, ((pathGraph n).dist x y : ℝ) = ‖φ x - φ y‖ ^ 2 :=
  (isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding (pathGraph n)).mp
    (isConditionallyNegDef_distanceMatrix_pathGraph n)


/-- PaperLib `SimpleGraph.qec` evaluation on finite path graphs: for `2 ≤ n`,
`(pathGraph n).qec = -1 / (1 + cos (π / n))`. -/
theorem qec_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).qec = -1 / (1 + Real.cos (Real.pi / (n : ℝ))) := by
  rw [← quadraticEmbeddingConstant_eq_qec, quadraticEmbeddingConstant_pathGraph hn]

end FinitePathGraphs

/-! ### 3. Infinite Path Graphs on `ℕ` and `ℤ` -/

section InfinitePathGraphs

/-- The nearest-neighbor line graph `SimpleGraph.natLineGraph` on `ℕ` coincides with the Hasse
graph `SimpleGraph.hasse ℕ`. -/
theorem natLineGraph_eq_hasse : natLineGraph = hasse ℕ := by
  ext a b
  rw [natLineGraph_adj, hasse_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact Or.inr ⟨by omega, fun _ hbc hca ↦ by omega⟩
    · exact Or.inl ⟨by omega, fun _ hac hcb ↦ by omega⟩
  · rcases h with ⟨hab, hcov⟩ | ⟨hba, hcov⟩
    · right
      by_contra hne
      exact hcov (c := a + 1) (by omega) (by omega)
    · left
      by_contra hne
      exact hcov (c := b + 1) (by omega) (by omega)

/-- The nearest-neighbor line graph `SimpleGraph.intLineGraph` on `ℤ` coincides with the Hasse
graph `SimpleGraph.hasse ℤ`. -/
theorem intLineGraph_eq_hasse : intLineGraph = hasse ℤ := by
  ext a b
  rw [intLineGraph_adj, hasse_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact Or.inr ⟨by omega, fun _ hbc hca ↦ by omega⟩
    · exact Or.inl ⟨by omega, fun _ hac hcb ↦ by omega⟩
  · rcases h with ⟨hab, hcov⟩ | ⟨hba, hcov⟩
    · right
      by_contra hne
      exact hcov (c := a + 1) (by omega) (by omega)
    · left
      by_contra hne
      exact hcov (c := b + 1) (by omega) (by omega)

/-- Exact natural-number graph distance in `SimpleGraph.natLineGraph`:
`natLineGraph.dist u v = |(u : ℤ) - (v : ℤ)|`. -/
@[simp]
theorem dist_natLineGraph (u v : ℕ) : natLineGraph.dist u v = ((u : ℤ) - (v : ℤ)).natAbs := by
  rw [SimpleGraph.dist, edist_natLineGraph, ENat.toNat_natCast]

/-- Exact natural-number graph distance in `SimpleGraph.intLineGraph`:
`intLineGraph.dist u v = |u - v|`. -/
@[simp]
theorem dist_intLineGraph (u v : ℤ) : intLineGraph.dist u v = (u - v).natAbs := by
  rw [SimpleGraph.dist, edist_intLineGraph, ENat.toNat_natCast]

/-- `Fin.val : Fin n → ℕ` is an isometric embedding from `pathGraph n` into `natLineGraph`. -/
theorem dist_natLineGraph_val {n : ℕ} (u v : Fin n) :
    natLineGraph.dist u.val v.val = (pathGraph n).dist u v := by
  rw [dist_natLineGraph, dist_pathGraph]

/-- `Nat.cast : ℕ → ℤ` is an isometric embedding from `natLineGraph` into `intLineGraph`. -/
theorem dist_intLineGraph_natCast (u v : ℕ) :
    intLineGraph.dist (u : ℤ) (v : ℤ) = natLineGraph.dist u v := by
  rw [dist_intLineGraph, dist_natLineGraph]

/-- For any `a : ℤ` and `N : ℕ`, `i ↦ a + i.val` is an isometric embedding from `pathGraph N` into
`intLineGraph`. -/
theorem dist_intLineGraph_add_val (a : ℤ) {N : ℕ} (i j : Fin N) :
    intLineGraph.dist (a + (i.val : ℤ)) (a + (j.val : ℤ)) = (pathGraph N).dist i j := by
  rw [dist_intLineGraph, dist_pathGraph, add_sub_add_left_eq_sub]

/-- Every `f ∈ zeroOneFinsupp ℤ` satisfies the strict inequality
`distQuadForm intLineGraph f < -1 / 2`. -/
theorem distQuadForm_intLineGraph_lt_neg_half {f : ℤ →₀ ℝ} (hf : f ∈ zeroOneFinsupp ℤ) :
    distQuadForm intLineGraph f < -1 / 2 := by
  have hf_pair := mem_zeroOneFinsupp_iff.mp hf
  have hne : f.support.Nonempty := by
    rcases f.support.eq_empty_or_nonempty with hemp | hne
    · have h2 := hf_pair.2
      simp [Finsupp.sum, hemp] at h2
    · exact hne
  set a : ℤ := f.support.min' hne
  set b : ℤ := f.support.max' hne
  set N : ℕ := (b - a).toNat + 2
  have hN : 2 ≤ N := by omega
  let e : Fin N ↪ ℤ := ⟨fun i ↦ a + (i.val : ℤ), fun i j hij ↦ Fin.ext (by dsimp at hij; omega)⟩
  let g : Fin N →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i : Fin N ↦ f (e i))
  have hg_emb : g.embDomain e = f := by
    ext x
    by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨i, rfl⟩
      simp [g]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hx]
      symm
      rw [← Finsupp.notMem_support_iff]
      intro hsupp
      apply hx
      have hax : a ≤ x := f.support.min'_le x hsupp
      have hxb : x ≤ b := f.support.le_max' x hsupp
      refine ⟨⟨(x - a).toNat, by omega⟩, ?_⟩
      change a + (((x - a).toNat : ℕ) : ℤ) = x
      omega
  have hg_mem : g ∈ zeroOneFinsupp (Fin N) := by
    rw [mem_zeroOneFinsupp_iff]
    have h1 := hf_pair.1
    have h2 := hf_pair.2
    rw [← hg_emb, Finsupp.sum_embDomain] at h1 h2
    exact ⟨h1, h2⟩
  have hqf : distQuadForm intLineGraph f = distQuadForm (pathGraph N) g := by
    rw [← hg_emb]
    exact distQuadForm_embDomain_of_dist_eq (e := e) (dist_intLineGraph_add_val a) g
  rw [hqf]
  exact (distQuadForm_le_quadraticEmbeddingConstant_of_fintype (pathGraph N) hg_mem).trans_lt
    (quadraticEmbeddingConstant_pathGraph_lt_neg_half hN)

/-- Every `f ∈ zeroOneFinsupp ℕ` satisfies the strict inequality
`distQuadForm natLineGraph f < -1 / 2`. -/
theorem distQuadForm_natLineGraph_lt_neg_half {f : ℕ →₀ ℝ} (hf : f ∈ zeroOneFinsupp ℕ) :
    distQuadForm natLineGraph f < -1 / 2 := by
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  rw [← distQuadForm_embDomain_of_dist_eq (e := e) dist_intLineGraph_natCast f]
  exact distQuadForm_intLineGraph_lt_neg_half (embDomain_mem_zeroOneFinsupp e hf)

/-- `qecSet intLineGraph` is bounded above in `ℝ`. -/
theorem bddAbove_qecSet_intLineGraph : BddAbove (qecSet intLineGraph) :=
  bddAbove_qecSet_of_forall_le (B := -1 / 2) fun _ hf ↦
    (distQuadForm_intLineGraph_lt_neg_half hf).le

/-- `qecSet natLineGraph` is bounded above in `ℝ`. -/
theorem bddAbove_qecSet_natLineGraph : BddAbove (qecSet natLineGraph) :=
  bddAbove_qecSet_of_forall_le (B := -1 / 2) fun _ hf ↦
    (distQuadForm_natLineGraph_lt_neg_half hf).le

private lemma neg_half_le_quadraticEmbeddingConstant_natLineGraph :
    -1 / 2 ≤ quadraticEmbeddingConstant natLineGraph := by
  refine le_of_tendsto tendsto_quadraticEmbeddingConstant_pathGraph
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact quadraticEmbeddingConstant_le_of_dist_eq (e := ⟨Fin.val, Fin.val_injective⟩)
    dist_natLineGraph_val bddAbove_qecSet_natLineGraph

private lemma quadraticEmbeddingConstant_intLineGraph_le_neg_half :
    quadraticEmbeddingConstant intLineGraph ≤ -1 / 2 :=
  (quadraticEmbeddingConstant_le_iff bddAbove_qecSet_intLineGraph).mpr
    fun _ hf ↦ (distQuadForm_intLineGraph_lt_neg_half hf).le

/-- The infinite path graph `natLineGraph` on `ℕ` has quadratic embedding constant `-1 / 2`. -/
theorem quadraticEmbeddingConstant_natLineGraph :
    quadraticEmbeddingConstant natLineGraph = -1 / 2 := by
  have hmono : quadraticEmbeddingConstant natLineGraph ≤ quadraticEmbeddingConstant intLineGraph :=
    quadraticEmbeddingConstant_le_of_dist_eq (e := ⟨Nat.cast, Nat.cast_injective⟩)
      dist_intLineGraph_natCast bddAbove_qecSet_intLineGraph
  exact le_antisymm (hmono.trans quadraticEmbeddingConstant_intLineGraph_le_neg_half)
    neg_half_le_quadraticEmbeddingConstant_natLineGraph

/-- The infinite path graph `intLineGraph` on `ℤ` has quadratic embedding constant `-1 / 2`. -/
theorem quadraticEmbeddingConstant_intLineGraph :
    quadraticEmbeddingConstant intLineGraph = -1 / 2 := by
  have hmono : quadraticEmbeddingConstant natLineGraph ≤ quadraticEmbeddingConstant intLineGraph :=
    quadraticEmbeddingConstant_le_of_dist_eq (e := ⟨Nat.cast, Nat.cast_injective⟩)
      dist_intLineGraph_natCast bddAbove_qecSet_intLineGraph
  exact le_antisymm quadraticEmbeddingConstant_intLineGraph_le_neg_half
    (neg_half_le_quadraticEmbeddingConstant_natLineGraph.trans hmono)

/-- Extended-real quadratic embedding constant of `natLineGraph`:
`erealQuadraticEmbeddingConstant natLineGraph = (-1 / 2 : EReal)`. -/
theorem erealQuadraticEmbeddingConstant_natLineGraph :
    erealQuadraticEmbeddingConstant natLineGraph = ((-1 / 2 : ℝ) : EReal) := by
  rw [← coe_quadraticEmbeddingConstant_eq bddAbove_qecSet_natLineGraph,
    quadraticEmbeddingConstant_natLineGraph]

/-- Extended-real quadratic embedding constant of `intLineGraph`:
`erealQuadraticEmbeddingConstant intLineGraph = (-1 / 2 : EReal)`. -/
theorem erealQuadraticEmbeddingConstant_intLineGraph :
    erealQuadraticEmbeddingConstant intLineGraph = ((-1 / 2 : ℝ) : EReal) := by
  rw [← coe_quadraticEmbeddingConstant_eq bddAbove_qecSet_intLineGraph,
    quadraticEmbeddingConstant_intLineGraph]

/-- Quadratic embedding constant of the Hasse path graph `SimpleGraph.hasse ℕ`:
`quadraticEmbeddingConstant (hasse ℕ) = -1 / 2`. -/
theorem quadraticEmbeddingConstant_hasse_nat : quadraticEmbeddingConstant (hasse ℕ) = -1 / 2 := by
  rw [← natLineGraph_eq_hasse, quadraticEmbeddingConstant_natLineGraph]

/-- Quadratic embedding constant of the Hasse path graph `SimpleGraph.hasse ℤ`:
`quadraticEmbeddingConstant (hasse ℤ) = -1 / 2`. -/
theorem quadraticEmbeddingConstant_hasse_int : quadraticEmbeddingConstant (hasse ℤ) = -1 / 2 := by
  rw [← intLineGraph_eq_hasse, quadraticEmbeddingConstant_intLineGraph]

/-- Extended-real quadratic embedding constant of `SimpleGraph.hasse ℕ`:
`erealQuadraticEmbeddingConstant (hasse ℕ) = (-1 / 2 : EReal)`. -/
theorem erealQuadraticEmbeddingConstant_hasse_nat :
    erealQuadraticEmbeddingConstant (hasse ℕ) = ((-1 / 2 : ℝ) : EReal) := by
  rw [← natLineGraph_eq_hasse, erealQuadraticEmbeddingConstant_natLineGraph]

/-- Extended-real quadratic embedding constant of `SimpleGraph.hasse ℤ`:
`erealQuadraticEmbeddingConstant (hasse ℤ) = (-1 / 2 : EReal)`. -/
theorem erealQuadraticEmbeddingConstant_hasse_int :
    erealQuadraticEmbeddingConstant (hasse ℤ) = ((-1 / 2 : ℝ) : EReal) := by
  rw [← intLineGraph_eq_hasse, erealQuadraticEmbeddingConstant_intLineGraph]

/-- On the infinite path graph `natLineGraph`, no finitely supported zero-sum unit vector attains
`quadraticEmbeddingConstant natLineGraph`. -/
theorem not_exists_mem_zeroOneFinsupp_distQuadForm_eq_natLineGraph :
    ¬ ∃ f ∈ zeroOneFinsupp ℕ,
      distQuadForm natLineGraph f = quadraticEmbeddingConstant natLineGraph := by
  rintro ⟨f, hf, heq⟩
  have hlt := distQuadForm_natLineGraph_lt_neg_half hf
  rw [heq, quadraticEmbeddingConstant_natLineGraph] at hlt
  exact lt_irrefl _ hlt

/-- On the infinite path graph `intLineGraph`, no finitely supported zero-sum unit vector attains
`quadraticEmbeddingConstant intLineGraph`. -/
theorem not_exists_mem_zeroOneFinsupp_distQuadForm_eq_intLineGraph :
    ¬ ∃ f ∈ zeroOneFinsupp ℤ,
      distQuadForm intLineGraph f = quadraticEmbeddingConstant intLineGraph := by
  rintro ⟨f, hf, heq⟩
  have hlt := distQuadForm_intLineGraph_lt_neg_half hf
  rw [heq, quadraticEmbeddingConstant_intLineGraph] at hlt
  exact lt_irrefl _ hlt

/-- The real distance matrix of `natLineGraph` is conditionally negative definite. -/
theorem isConditionallyNegDef_distanceMatrix_natLineGraph :
    TauCeti.IsConditionallyNegDef (natLineGraph.distanceMatrix ℝ) := by
  rw [isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos
    bddAbove_qecSet_natLineGraph, quadraticEmbeddingConstant_natLineGraph]
  norm_num

/-- The real distance matrix of `intLineGraph` is conditionally negative definite. -/
theorem isConditionallyNegDef_distanceMatrix_intLineGraph :
    TauCeti.IsConditionallyNegDef (intLineGraph.distanceMatrix ℝ) := by
  rw [isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos
    bddAbove_qecSet_intLineGraph, quadraticEmbeddingConstant_intLineGraph]
  norm_num

/-- The infinite path graph `natLineGraph` on `ℕ` admits an isometric quadratic embedding into a
real Hilbert space. -/
theorem exists_hilbert_embedding_natLineGraph :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : ℕ → H), ∀ x y : ℕ, (natLineGraph.dist x y : ℝ) = ‖φ x - φ y‖ ^ 2 :=
  (isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding natLineGraph).mp
    isConditionallyNegDef_distanceMatrix_natLineGraph

/-- The infinite path graph `intLineGraph` on `ℤ` admits an isometric quadratic embedding into a
real Hilbert space. -/
theorem exists_hilbert_embedding_intLineGraph :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : ℤ → H), ∀ x y : ℤ, (intLineGraph.dist x y : ℝ) = ‖φ x - φ y‖ ^ 2 :=
  (isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding intLineGraph).mp
    isConditionallyNegDef_distanceMatrix_intLineGraph

end InfinitePathGraphs

/-! ### 4. Second Distance Eigenvalue Comparison and Explicit Maximizer Attainment -/

section EigenvalueComparisonAndMaximizer

/-- For even `n ≥ 2`, the second distance eigenvalue $\lambda_2(P_n)$ equals the quadratic embedding
constant $\mathrm{QEC}(P_n)$. -/
theorem distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ =
      quadraticEmbeddingConstant (pathGraph n) := by
  refine le_antisymm (distEigenvalues_one_le_quadraticEmbeddingConstant (pathGraph n) _) ?_
  rw [quadraticEmbeddingConstant_pathGraph hn]
  exact le_distEigenvalues_one_pathGraph_of_even hn heven

/-- For even `n ≥ 2`, the second distance eigenvalue of `pathGraph n` equals
$-1 / (1 + \cos(\pi / n))$. -/
theorem distEigenvalues_one_pathGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ =
      -1 / (1 + Real.cos (Real.pi / (n : ℝ))) := by
  rw [distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_of_even hn heven,
    quadraticEmbeddingConstant_pathGraph hn]

/-- For odd `n ≥ 2`, the second distance eigenvalue $\lambda_2(P_n)$ is strictly less than the
quadratic embedding constant $\mathrm{QEC}(P_n)$. -/
theorem distEigenvalues_one_pathGraph_lt_quadraticEmbeddingConstant_of_odd {n : ℕ} (hn : 2 ≤ n)
    (hodd : Odd n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ <
      quadraticEmbeddingConstant (pathGraph n) := by
  rw [quadraticEmbeddingConstant_pathGraph hn]
  exact distEigenvalues_one_pathGraph_lt_of_odd hn hodd

/-- For `n ≥ 2`, $\lambda_2(P_n) = \mathrm{QEC}(P_n)$ holds if and only if $n$ is even. -/
theorem distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_iff_even {n : ℕ} (hn : 2 ≤ n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ =
      quadraticEmbeddingConstant (pathGraph n) ↔ Even n := by
  refine ⟨fun heq ↦ ?_, distEigenvalues_one_pathGraph_eq_quadraticEmbeddingConstant_of_even hn⟩
  by_contra hnot
  exact (distEigenvalues_one_pathGraph_lt_quadraticEmbeddingConstant_of_odd hn
    (Nat.not_even_iff_odd.mp hnot)).ne heq

/-- Complete Ruzieh–Powers piecewise formula for the second distance eigenvalue $\lambda_2(P_n)$ of
`pathGraph n` (`n ≥ 2`): $-1 / (1 + \cos(\pi / n))$ when $n$ is even, and
$-1 / (1 - \cos \theta^*)$ when $n$ is odd, where $\theta^* = \mathrm{pathOddSecondEigenAngle}\ n$
is the greatest solution in $(0, \pi)$ of $\tan(\theta / 2) \tan(n \theta / 2) = -1 / n$. -/
theorem distEigenvalues_one_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ =
      if Even n then -1 / (1 + Real.cos (Real.pi / (n : ℝ)))
      else -1 / (1 - Real.cos (pathOddSecondEigenAngle n)) := by
  split_ifs with heven
  · exact distEigenvalues_one_pathGraph_of_even hn heven
  · exact distEigenvalues_one_pathGraph_of_odd hn (Nat.not_even_iff_odd.mp heven)

/-- For `n ≥ 2`, the normalized zero-sum unit vector `normedPathQecMaximizer n` in
`zeroOneFinsupp (Fin n)` attains `quadraticEmbeddingConstant (pathGraph n)`. -/
theorem distQuadForm_normedPathQecMaximizer_eq_quadraticEmbeddingConstant {n : ℕ} (hn : 2 ≤ n) :
    distQuadForm (pathGraph n) (normedPathQecMaximizer n) =
      quadraticEmbeddingConstant (pathGraph n) := by
  rw [distQuadForm_normedPathQecMaximizer hn, quadraticEmbeddingConstant_pathGraph hn]

/-- For even `n ≥ 2`, `pathQecMaximizer n` is an eigenvector of the real distance matrix of
`pathGraph n` corresponding to the second distance eigenvalue $\lambda_2(P_n)$. -/
theorem distanceMatrix_mulVec_pathQecMaximizer_eq_distEigenvalues_one_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    (pathGraph n).distanceMatrix ℝ *ᵥ pathQecMaximizer n =
      distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ •
        pathQecMaximizer n := by
  rw [distEigenvalues_one_pathGraph_of_even hn heven]
  exact distanceMatrix_mulVec_pathQecMaximizer_of_even hn heven

end EigenvalueComparisonAndMaximizer

end Papers.arxiv_2201_01351
