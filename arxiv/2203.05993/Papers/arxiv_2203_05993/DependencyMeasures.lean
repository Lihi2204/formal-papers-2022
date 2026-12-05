module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Niklas Wulkow, "Measuring dependencies between
variables of a dynamical system using fuzzy affiliations", arXiv:2203.05993v1,
https://arxiv.org/abs/2203.05993v1. Original paper copyright (c) 2022 Niklas Wulkow, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic

/-!
# Dependency Measures on Column-Stochastic Fuzzy-Affiliation Matrices

Formalization of `DependencyAnalysis.tex` (`\label{sec:dependency}`) and `Appendix.tex`
(`\label{sec:proofs}`) of Niklas Wulkow, *Measuring dependencies between variables of a dynamical
system using fuzzy affiliations*, `arXiv:2203.05993v1`.

## Main declarations

- **SVD & row variance**: `Matrix.nuclearNorm_eq_sum_min_singularValues`,
  `Matrix.rank_eq_card_pos_singularValues`, `Matrix.exists_svd_eq_sum_smul_vecMulVec_rank`,
  `Matrix.rowMean`, `Matrix.rowSampleVariance`, `Matrix.avgRowVariance`, `Matrix.schattenDepMatrix`,
  `Matrix.varianceDepMatrix`, `Matrix.relDepDiff`.
- **Permutations & extrema**: `Matrix.IsPermMatrix`, `Matrix.isPermMatrix_iff_exists_perm`,
  `Matrix.HasPermSubmatrixOfRowDeletion`, `Matrix.nuclearNorm_le_of_mem_colStochasticSet`,
  `Matrix.nuclearNorm_lt_col_of_lt`, `Matrix.nuclearNorm_eq_col_iff_hasPermSubmatrixOfRowDeletion`,
  `Matrix.isGreatest_nuclearNorm_colStochasticSet_of_le`,
  `Matrix.isLeast_nuclearNorm_colStochasticSet`, `Matrix.nuclearNorm_eq_sqrt_div_iff_uniform`,
  `Matrix.avgRowVariance_eq_zero_iff_col_eq`, `Matrix.isLeast_avgRowVariance_colStochasticSet`,
  `Matrix.avgRowVariance_eq_inv_iff_isPermMatrix`,
  `Matrix.avgRowVariance_eq_inv_iff_hasPermSubmatrixOfRowDeletion`.
- **Resolution of `KY < KX` conjectures**: `Matrix.IsBalancedBinaryColStochastic`,
  `Matrix.exists_isBalancedBinaryColStochastic`,
  `Matrix.isMaxOn_nuclearNorm_colStochasticSet_iff_balanced`,
  `Matrix.isMaxOn_avgRowVariance_colStochasticSet_iff_balanced`,
  `Matrix.isBalancedBinaryColStochastic_iff_exists_perm_split`,
  `Matrix.fin2_fin5_balanced_not_perm_split`.

## Source correspondence

`\label{eq:SVDscalar}`, `\label{eq:Mmatrix}`, `\label{lem:maxschatten_m}`,
`\label{lem:schattenminimalKY>KX}`, `\label{lem:schattenminimizer}`,
`\label{lem:variancemaximizer_KY>KX}`, `\label{lem:varianceminimizer}`,
`\label{lem:schattenminimalKY<KX}`, `\label{lem:variancemaximizer_KY<KX}`.

See `README.md#formalization-notes` for statement notes on `\label{lem:schattenminimizer}`
(`√(K_X / K_Y)` vs. `1`), `\label{lem:maxschatten_m}` (`< m` for `1 ≤ n < m`), and
`\label{lem:schattenminimalKY<KX}` / `\label{lem:variancemaximizer_KY<KX}` (`K_X ≤ 2 * K_Y`
threshold).
-/

@[expose] public section

namespace Papers.arxiv_2203_05993
open Matrix
open scoped Matrix

/-! ### 1. Schatten-1 Norm and Singular Value Decomposition -/
section SchattenAndSVD
/-- `nuclearNorm Λ` is the sum of the first `min KX KY` singular values of `Λ.toEuclideanLin`. -/
theorem nuclearNorm_eq_sum_min_singularValues {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    nuclearNorm Λ = ∑ i : Fin (min KX KY), Λ.toEuclideanLin.singularValues i := by
  have hD := isOrderedThinSVD_canonicalThinSVD Λ; rw [hD.1.nuclearNorm_eq]
  exact (Finset.sum_congr rfl fun i _ ↦ hD.singularValues_eq i).trans
    (Finset.sum_equiv (finCongr (min_comm KY KX)) (fun _ ↦ by simp) (fun _ _ ↦ rfl))
/-- `Λ.rank` equals the number of positive singular values among the first `min KX KY`. -/
theorem rank_eq_card_pos_singularValues {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    Λ.rank = (Finset.univ.filter fun i : Fin (min KX KY) ↦
      0 < Λ.toEuclideanLin.singularValues i).card := by
  have hD := isOrderedThinSVD_canonicalThinSVD Λ; rw [← hD.card_pos_eq_rank]
  refine Finset.card_bij (fun i _ ↦ finCongr (min_comm KY KX) i)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ (finCongr (min_comm KY KX)).injective h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply, Fin.val_cast] at hi ⊢
    rwa [← hD.singularValues_eq i]
  · refine ⟨(finCongr (min_comm KY KX)).symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hD.singularValues_eq]; simpa using hj
private lemma sum_fin_castLE_eq {a b : ℕ} (hab : a ≤ b) {M : Type*} [AddCommMonoid M]
    (f : Fin b → M) (hf : ∀ k : Fin b, a ≤ k.1 → f k = 0) :
    ∑ k : Fin b, f k = ∑ l : Fin a, f (Fin.castLE hab l) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hab)))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hab h
  · exact fun k _ hk ↦ hf k (Nat.le_of_not_lt fun hlt ↦
      hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))
/-- Orthogonal SVD rank-one expansion of `Λ : Matrix (Fin KY) (Fin KX) ℝ` over `Fin Λ.rank`. -/
theorem exists_svd_eq_sum_smul_vecMulVec_rank {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    ∃ (U : Matrix (Fin KY) (Fin KY) ℝ) (V : Matrix (Fin KX) (Fin KX) ℝ)
      (hY : Λ.rank ≤ KY) (hX : Λ.rank ≤ KX),
      U ∈ Matrix.orthogonalGroup (Fin KY) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin KX) ℝ ∧
      Λ = ∑ i : Fin Λ.rank, Λ.toEuclideanLin.singularValues i •
        Matrix.vecMulVec (fun a ↦ U a (Fin.castLE hY i)) (fun b ↦ V b (Fin.castLE hX i)) := by
  obtain ⟨D, hD⟩ := exists_fullSVD Λ
  have hY : Λ.rank ≤ KY := by simpa only [Fintype.card_fin] using Λ.rank_le_card_height
  have hX : Λ.rank ≤ KX := by simpa only [Fintype.card_fin] using Λ.rank_le_card_width
  have hr : Λ.rank ≤ min KY KX := le_min hY hX; have hthin := hD.toOrderedThinSVD
  rcases (FullSVD.isFullSVD_iff D Λ).mp hD with ⟨hU, hV, _, _, _⟩
  refine ⟨D.U, D.V, hY, hX, hU, hV, ?_⟩
  conv_lhs => rw [hthin.1.eq_sum_smul_vecMulVec]
  rw [sum_fin_castLE_eq hr _ fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : D.toThin.s (Fin.castLE hr i) = Λ.toEuclideanLin.singularValues i := by
      simpa using hthin.singularValues_eq (Fin.castLE hr i)
    rw [hs]; rfl
  · have hnp : ¬ 0 < D.toThin.s k := by rw [hthin.singularValues_pos_iff_lt_rank]; omega
    simp [le_antisymm (not_lt.mp hnp) (((CompactSVD.isCompactSVD_iff _ _).mp hthin.1).2.2.1 k)]
end SchattenAndSVD

/-! ### 2. Average Row Variance, Dependency Matrices, and Relative Difference -/
section AverageRowVariance
/-- Arithmetic mean `(KX : ℝ)⁻¹ * ∑ j, Λ i j` of the `i`-th row of `Λ`. -/
noncomputable def rowMean {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (i : Fin KY) : ℝ :=
  (KX : ℝ)⁻¹ * ∑ j : Fin KX, Λ i j
/-- Definitional expansion of `Matrix.rowMean`. -/
theorem rowMean_def {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (i : Fin KY) :
    rowMean Λ i = (KX : ℝ)⁻¹ * ∑ j : Fin KX, Λ i j := rfl
/-- Sample variance `((KX : ℝ) - 1)⁻¹ * ∑ j, (Λ i j - rowMean Λ i) ^ 2` of the `i`-th row of `Λ`. -/
noncomputable def rowSampleVariance {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (i : Fin KY) : ℝ :=
  ((KX : ℝ) - 1)⁻¹ * ∑ j : Fin KX, (Λ i j - rowMean Λ i) ^ 2
/-- Definitional expansion of `Matrix.rowSampleVariance`. -/
theorem rowSampleVariance_def {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (i : Fin KY) :
    rowSampleVariance Λ i = ((KX : ℝ) - 1)⁻¹ * ∑ j : Fin KX, (Λ i j - rowMean Λ i) ^ 2 := rfl
/-- For `1 < KX`, the sample variance of every row is nonnegative. -/
theorem rowSampleVariance_nonneg {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (hKX : 1 < KX)
    (i : Fin KY) : 0 ≤ rowSampleVariance Λ i := by
  rw [rowSampleVariance_def]; have h1 : (1 : ℝ) < (KX : ℝ) := by exact_mod_cast hKX
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For `1 < KX`, `rowSampleVariance Λ i = 0` holds iff the `i`-th row of `Λ` is constant. -/
theorem rowSampleVariance_eq_zero_iff {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hKX : 1 < KX) (i : Fin KY) :
    rowSampleVariance Λ i = 0 ↔ ∀ j₁ j₂ : Fin KX, Λ i j₁ = Λ i j₂ := by
  have h1 : (1 : ℝ) < (KX : ℝ) := by exact_mod_cast hKX
  have hsub : (0 : ℝ) < (KX : ℝ) - 1 := by linarith
  have hKX0 : (KX : ℝ) ≠ 0 := by positivity
  rw [rowSampleVariance_def, mul_eq_zero, inv_eq_zero]
  simp only [hsub.ne', false_or, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h j₁ j₂ ↦ (h j₁).trans (h j₂).symm, fun h j ↦ ?_⟩
  rw [rowMean_def, Finset.sum_congr rfl fun k _ ↦ h k j, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hKX0]
/-- Expansion `((KX : ℝ) - 1) * rowSampleVariance Λ i = ∑ j, Λ i j ^ 2 - KX⁻¹ * (∑ j, Λ i j) ^ 2`.
-/
theorem mul_rowSampleVariance_eq {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (hKX : 1 < KX)
    (i : Fin KY) :
    ((KX : ℝ) - 1) * rowSampleVariance Λ i =
      (∑ j : Fin KX, Λ i j ^ 2) - (KX : ℝ)⁻¹ * (∑ j : Fin KX, Λ i j) ^ 2 := by
  have h1 : (1 : ℝ) < (KX : ℝ) := by exact_mod_cast hKX
  have hsub : (KX : ℝ) - 1 ≠ 0 := by linarith
  have hKX0 : (KX : ℝ) ≠ 0 := by linarith
  rw [rowSampleVariance_def, mul_inv_cancel_left₀ hsub]; set s : ℝ := ∑ j : Fin KX, Λ i j
  calc ∑ j : Fin KX, (Λ i j - rowMean Λ i) ^ 2
      = (∑ j : Fin KX, Λ i j ^ 2) - 2 * rowMean Λ i * s + (KX : ℝ) * rowMean Λ i ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, s]
        have : ∑ x : Fin KX, 2 * Λ i x * rowMean Λ i = 2 * rowMean Λ i * ∑ x : Fin KX, Λ i x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this]
    _ = (∑ j : Fin KX, Λ i j ^ 2) - (KX : ℝ)⁻¹ * s ^ 2 := by
        rw [rowMean_def]; change (∑ j : Fin KX, Λ i j ^ 2) - 2 * ((KX : ℝ)⁻¹ * s) * s +
          (KX : ℝ) * ((KX : ℝ)⁻¹ * s) ^ 2 = _
        field_simp [hKX0]; ring
/-- Average statistical row variance `(KY : ℝ)⁻¹ * ∑ i, rowSampleVariance Λ i`. -/
noncomputable def avgRowVariance {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) : ℝ :=
  (KY : ℝ)⁻¹ * ∑ i : Fin KY, rowSampleVariance Λ i
/-- Definitional expansion of `Matrix.avgRowVariance`. -/
theorem avgRowVariance_def {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    avgRowVariance Λ = (KY : ℝ)⁻¹ * ∑ i : Fin KY, rowSampleVariance Λ i := rfl
/-- For `1 < KX`, `Matrix.avgRowVariance Λ` is nonnegative. -/
theorem avgRowVariance_nonneg {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (hKX : 1 < KX) :
    0 ≤ avgRowVariance Λ :=
  avgRowVariance_def Λ ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg KY))
    (Finset.sum_nonneg fun i _ ↦ rowSampleVariance_nonneg Λ hKX i)
/-- Sum-of-squares identity for `Matrix.avgRowVariance` when `1 ≤ KY` and `1 < KX`. -/
theorem mul_avgRowVariance_eq {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ)
    (hKY : 1 ≤ KY) (hKX : 1 < KX) :
    ((KX : ℝ) - 1) * (KY : ℝ) * avgRowVariance Λ = (∑ i : Fin KY, ∑ j : Fin KX, Λ i j ^ 2) -
        (KX : ℝ)⁻¹ * ∑ i : Fin KY, (∑ j : Fin KX, Λ i j) ^ 2 := by
  have hKY0 : (KY : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgRowVariance_def, mul_assoc, mul_inv_cancel_left₀ hKY0, Finset.mul_sum]
  simp_rw [mul_rowSampleVariance_eq Λ hKX, Finset.sum_sub_distrib, ← Finset.mul_sum]
private noncomputable def centeredEntry {KY KX : ℕ} (i : Fin KY) (j : Fin KX) :
    Matrix (Fin KY) (Fin KX) ℝ →ₗ[ℝ] ℝ where
  toFun Λ := Λ i j - rowMean Λ i
  map_add' A B := by
    simp only [rowMean_def, Matrix.add_apply, Finset.sum_add_distrib, mul_add]; ring
  map_smul' c A := by
    simp only [rowMean_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring
/-- For `1 < KX`, `Matrix.avgRowVariance` is convex on `Matrix (Fin KY) (Fin KX) ℝ`. -/
theorem convexOn_avgRowVariance {KY KX : ℕ} (hKX : 1 < KX) :
    ConvexOn ℝ (Set.univ : Set (Matrix (Fin KY) (Fin KX) ℝ))
      (avgRowVariance (KY := KY) (KX := KX)) := by
  have h1 : (1 : ℝ) < (KX : ℝ) := by exact_mod_cast hKX
  set c := (KY : ℝ)⁻¹ * ((KX : ℝ) - 1)⁻¹
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg KY)) (inv_nonneg.mpr (by linarith))
  have hexp (A : Matrix (Fin KY) (Fin KX) ℝ) :
      avgRowVariance A = c * ∑ i : Fin KY, ∑ j : Fin KX, (centeredEntry i j A) ^ 2 := by
    simp only [avgRowVariance_def, rowSampleVariance_def, ← Finset.mul_sum, mul_assoc, c]; rfl
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩; simp only [hexp, smul_eq_mul]
  rw [show a * (c * ∑ i, ∑ j, (centeredEntry i j A) ^ 2) +
      b * (c * ∑ i, ∑ j, (centeredEntry i j B) ^ 2) =
    c * ∑ i, ∑ j, (a * (centeredEntry i j A) ^ 2 + b * (centeredEntry i j B) ^ 2) by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) hc
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set u := centeredEntry i j A; set v := centeredEntry i j B
  have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
/-- Pairwise Schatten-1 dependency matrix `(i, j) ↦ nuclearNorm (Λ i j)`. -/
noncomputable def schattenDepMatrix {ι : Type*} {K : ℕ}
    (Λ : ι → ι → Matrix (Fin K) (Fin K) ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ nuclearNorm (Λ i j)
/-- Definitional expansion of `Matrix.schattenDepMatrix`. -/
theorem schattenDepMatrix_def {ι : Type*} {K : ℕ} (Λ : ι → ι → Matrix (Fin K) (Fin K) ℝ) :
    schattenDepMatrix Λ = Matrix.of fun i j ↦ nuclearNorm (Λ i j) := rfl
@[simp, grind =] theorem schattenDepMatrix_apply {ι : Type*} {K : ℕ}
    (Λ : ι → ι → Matrix (Fin K) (Fin K) ℝ) (i j : ι) :
    schattenDepMatrix Λ i j = nuclearNorm (Λ i j) := rfl
/-- Pairwise average-row-variance dependency matrix `(i, j) ↦ avgRowVariance (Λ i j)`. -/
noncomputable def varianceDepMatrix {ι : Type*} {K : ℕ}
    (Λ : ι → ι → Matrix (Fin K) (Fin K) ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ avgRowVariance (Λ i j)
/-- Definitional expansion of `Matrix.varianceDepMatrix`. -/
theorem varianceDepMatrix_def {ι : Type*} {K : ℕ} (Λ : ι → ι → Matrix (Fin K) (Fin K) ℝ) :
    varianceDepMatrix Λ = Matrix.of fun i j ↦ avgRowVariance (Λ i j) := rfl
@[simp, grind =] theorem varianceDepMatrix_apply {ι : Type*} {K : ℕ}
    (Λ : ι → ι → Matrix (Fin K) (Fin K) ℝ) (i j : ι) :
    varianceDepMatrix Λ i j = avgRowVariance (Λ i j) := rfl
/-- Relative directional dependency difference `(M i j - M j i) / max (M i j) (M j i)`. -/
noncomputable def relDepDiff {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  (M i j - M j i) / max (M i j) (M j i)
/-- Definitional expansion of `Matrix.relDepDiff`. -/
theorem relDepDiff_def {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    relDepDiff M i j = (M i j - M j i) / max (M i j) (M j i) := rfl
@[simp, grind =] theorem relDepDiff_self {ι : Type*} (M : Matrix ι ι ℝ) (i : ι) :
    relDepDiff M i i = 0 := by simp [relDepDiff_def]
/-- Antisymmetry of `Matrix.relDepDiff` under swapping `i` and `j`. -/
theorem relDepDiff_swap {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    relDepDiff M j i = -relDepDiff M i j := by
  rw [relDepDiff_def, relDepDiff_def, max_comm (M j i) (M i j), ← neg_sub, neg_div]
/-- For nonnegative entries `0 ≤ M i j` and `0 ≤ M j i`, `|relDepDiff M i j| ≤ 1`. -/
theorem abs_relDepDiff_le_one {ι : Type*} {M : Matrix ι ι ℝ} {i j : ι}
    (hij : 0 ≤ M i j) (hji : 0 ≤ M j i) : |relDepDiff M i j| ≤ 1 := by
  rw [relDepDiff_def]; rcases (hij.trans (le_max_left _ _)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le.mpr ⟨by linarith [le_max_right (M i j) (M j i)],
      by linarith [le_max_left (M i j) (M j i)]⟩
/-- When `0 < max (M i j) (M j i)`, `0 < relDepDiff M i j` holds iff `M j i < M i j`. -/
theorem relDepDiff_pos_iff {ι : Type*} {M : Matrix ι ι ℝ} {i j : ι}
    (hmax : 0 < max (M i j) (M j i)) : 0 < relDepDiff M i j ↔ M j i < M i j := by
  rw [relDepDiff_def, div_pos_iff_of_pos_right hmax, sub_pos]
end AverageRowVariance

/-! ### 3. Permutation Matrices and Row-Deletion Submatrices -/
section PermMatrices
/-- A square `(0, 1)`-matrix `A` is a permutation matrix if each row and column has a unique `1`. -/
def IsPermMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A ∈ zeroOneSet (Fin n) (Fin n) ∧ (∀ i, ∃! j, A i j = 1) ∧ (∀ j, ∃! i, A i j = 1)
/-- Definitional expansion of `Matrix.IsPermMatrix`. -/
theorem isPermMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPermMatrix A ↔
      A ∈ zeroOneSet (Fin n) (Fin n) ∧ (∀ i, ∃! j, A i j = 1) ∧ (∀ j, ∃! i, A i j = 1) := Iff.rfl
@[grind =] theorem isPermMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermMatrix A ↔
      A ∈ zeroOneSet (Fin n) (Fin n) ∧ (∀ i, ∃! j, A i j = 1) ∧ (∀ j, ∃! i, A i j = 1) := Iff.rfl
/-- `IsPermMatrix A` holds iff `A = σ.permMatrix ℝ` for some `σ : Equiv.Perm (Fin n)`. -/
theorem isPermMatrix_iff_exists_perm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsPermMatrix A ↔ ∃ σ : Equiv.Perm (Fin n), A = σ.permMatrix ℝ := by
  rw [isPermMatrix_iff]; constructor
  · rintro ⟨h01, hrow, hcol⟩
    let g : Fin n → Fin n := fun i ↦ (hrow i).choose
    have hg_spec (i : Fin n) : A i (g i) = 1 ∧ ∀ j, A i j = 1 → j = g i := (hrow i).choose_spec
    have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
      (hcol (g i₁)).unique (hg_spec i₁).1 (h ▸ (hg_spec i₂).1)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨σ, ?_⟩; ext i j; simp only [PEquiv.toMatrix_toPEquiv_apply]
    by_cases hij : j = σ i
    · rw [hij, Pi.single_eq_same]; exact (hg_spec i).1
    · rw [Pi.single_eq_of_ne hij]
      exact (mem_zeroOneSet_iff.mp h01 i j).resolve_right fun h1 ↦ hij ((hg_spec i).2 j h1)
  · rintro ⟨σ, rfl⟩
    refine ⟨permMatrix_mem_zeroOneSet σ, fun i ↦ ⟨σ i, by simp, fun j hj ↦ ?_⟩,
      fun j ↦ ⟨σ.symm j, by simp, fun i hi ↦ ?_⟩⟩
    · simp only [PEquiv.toMatrix_toPEquiv_apply] at hj
      by_contra hne; rw [Pi.single_eq_of_ne hne] at hj; exact zero_ne_one hj
    · simp only [PEquiv.toMatrix_toPEquiv_apply] at hi; by_contra hne
      rw [Pi.single_eq_of_ne (fun h ↦ hne (σ.symm_apply_eq.mpr h).symm)] at hi; exact zero_ne_one hi
/-- Every permutation matrix lies in `Matrix.colStochasticSet`. -/
theorem IsPermMatrix.mem_colStochasticSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPermMatrix A) : A ∈ colStochasticSet (Fin n) (Fin n) := by
  obtain ⟨σ, rfl⟩ := isPermMatrix_iff_exists_perm.mp h; exact mem_colStochasticSet_same_iff.mpr
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      permMatrix_mem_doublyStochastic).2
/-- Predicate asserting that `Λ` yields a `KX × KX` permutation matrix upon selecting `KX` rows. -/
def HasPermSubmatrixOfRowDeletion {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) : Prop :=
  ∃ e : Fin KX ↪ Fin KY, IsPermMatrix (Λ.submatrix e id)
/-- Definitional expansion of `Matrix.HasPermSubmatrixOfRowDeletion`. -/
theorem hasPermSubmatrixOfRowDeletion_def {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    HasPermSubmatrixOfRowDeletion Λ ↔ ∃ e : Fin KX ↪ Fin KY, IsPermMatrix (Λ.submatrix e id) :=
  Iff.rfl
@[grind =] theorem hasPermSubmatrixOfRowDeletion_iff {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ} :
    HasPermSubmatrixOfRowDeletion Λ ↔ ∃ e : Fin KX ↪ Fin KY, IsPermMatrix (Λ.submatrix e id) :=
  Iff.rfl
/-- On square matrices, `HasPermSubmatrixOfRowDeletion Λ` is equivalent to `IsPermMatrix Λ`. -/
theorem hasPermSubmatrixOfRowDeletion_same_iff {KX : ℕ} {Λ : Matrix (Fin KX) (Fin KX) ℝ} :
    HasPermSubmatrixOfRowDeletion Λ ↔ IsPermMatrix Λ := by
  rw [hasPermSubmatrixOfRowDeletion_iff]
  refine ⟨fun ⟨e, hP⟩ ↦ ?_, fun hP ↦ ⟨Function.Embedding.refl _, hP⟩⟩
  let τ : Equiv.Perm (Fin KX) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  obtain ⟨σ, hσ⟩ := isPermMatrix_iff_exists_perm.mp hP
  refine isPermMatrix_iff_exists_perm.mpr ⟨τ.symm.trans σ, ?_⟩; ext i j
  have hτ : e (τ.symm i) = i := τ.apply_symm_apply i
  simpa only [Matrix.submatrix_apply, id_eq, hτ, PEquiv.toMatrix_toPEquiv_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply] using
    congrFun (congrFun hσ (τ.symm i)) j
/-- For `Λ ∈ colStochasticSet (Fin KY) (Fin KX)`, `HasPermSubmatrixOfRowDeletion Λ` holds iff `Λ`
has entries `if i = f j then 1 else 0` for an injection `f : Fin KX ↪ Fin KY`. -/
theorem hasPermSubmatrixOfRowDeletion_iff_exists_embedding {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    HasPermSubmatrixOfRowDeletion Λ ↔
      ∃ f : Fin KX ↪ Fin KY, ∀ i j, Λ i j = if i = f j then 1 else 0 := by
  rcases mem_colStochasticSet_iff.mp hΛ with ⟨hnonneg, hcol⟩
  rw [hasPermSubmatrixOfRowDeletion_iff]; constructor
  · rintro ⟨e, hP⟩
    obtain ⟨σ, hσ⟩ := isPermMatrix_iff_exists_perm.mp hP
    let f : Fin KX ↪ Fin KY := σ.symm.toEmbedding.trans e; refine ⟨f, fun i j ↦ ?_⟩
    have hf1 : Λ (f j) j = 1 := by
      simpa only [f, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Matrix.submatrix_apply, id_eq, PEquiv.toMatrix_toPEquiv_apply, σ.apply_symm_apply,
        Pi.single_eq_same] using congrFun (congrFun hσ (σ.symm j)) j
    by_cases hij : i = f j
    · rw [ite_eq_left hij, hij, hf1]
    · rw [ite_eq_right hij]
      have hsum := hcol j; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f j)), hf1] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k j).mp (by linarith) i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  · rintro ⟨f, hf⟩; refine ⟨f, isPermMatrix_iff_exists_perm.mpr ⟨1, ?_⟩⟩
    ext i j; simp [Matrix.submatrix_apply, hf, f.injective.eq_iff]
end PermMatrices

/-! ### 4. Product-Simplex Decomposition and Binary Column-Stochastic Matrices -/
section ProductSimplex
private def binaryColMatrix {KY KX : ℕ} (f : Fin KX → Fin KY) : Matrix (Fin KY) (Fin KX) ℝ :=
  Matrix.of fun i j ↦ if i = f j then 1 else 0
private def fiberCard {KY KX : ℕ} (f : Fin KX → Fin KY) (i : Fin KY) : ℕ :=
  (Finset.univ.filter fun j : Fin KX ↦ f j = i).card
private def prodWeight {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) (f : Fin KX → Fin KY) : ℝ :=
  ∏ j : Fin KX, Λ (f j) j
private lemma binaryColMatrix_mem_zeroOneSet {KY KX : ℕ} (f : Fin KX → Fin KY) :
    binaryColMatrix f ∈ zeroOneSet (Fin KY) (Fin KX) := by
  rw [mem_zeroOneSet_iff]; intro i j
  simp only [binaryColMatrix, Matrix.of_apply]; split_ifs <;> simp
private lemma binaryColMatrix_mem_colStochasticSet {KY KX : ℕ} (f : Fin KX → Fin KY) :
    binaryColMatrix f ∈ colStochasticSet (Fin KY) (Fin KX) :=
  mem_colStochasticSet_iff.mpr ⟨fun i j ↦ by
      simp only [binaryColMatrix, Matrix.of_apply]; split_ifs <;> norm_num,
    fun j ↦ by simp [binaryColMatrix]⟩
private lemma rowSum_binaryColMatrix {KY KX : ℕ} (f : Fin KX → Fin KY) (i : Fin KY) :
    ∑ j : Fin KX, binaryColMatrix f i j = (fiberCard f i : ℝ) := by
  simp only [fiberCard, Finset.card_filter, Nat.cast_sum, binaryColMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : i = f j <;> simp [h, eq_comm]
private lemma sum_fiberCard {KY KX : ℕ} (f : Fin KX → Fin KY) :
    ∑ i : Fin KY, fiberCard f i = KX := by
  simp only [fiberCard, Finset.card_filter]; rw [Finset.sum_comm]; simp
private lemma injective_iff_fiberCard_le_one {KY KX : ℕ} (f : Fin KX → Fin KY) :
    Function.Injective f ↔ ∀ i : Fin KY, fiberCard f i ≤ 1 :=
  ⟨fun hinj i ↦ Finset.card_le_one.mpr fun _ hj₁ _ hj₂ ↦
      hinj ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm),
    fun hcard j₁ j₂ hfeq ↦ by
      by_contra hjne
      have h2 : 2 ≤ fiberCard f (f j₁) :=
        Finset.one_lt_card_iff.mpr ⟨j₁, j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq.symm⟩, hjne⟩
      exact absurd (hcard (f j₁)) (by omega)⟩
private lemma prodWeight_nonneg {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) (f : Fin KX → Fin KY) : 0 ≤ prodWeight Λ f :=
  Finset.prod_nonneg fun j _ ↦ (mem_colStochasticSet_iff.mp hΛ).1 (f j) j
private lemma sum_prodWeight {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    ∑ f : Fin KX → Fin KY, prodWeight Λ f = 1 := by
  simpa only [prodWeight, (mem_colStochasticSet_iff.mp hΛ).2, Finset.prod_const_one] using
    (Fintype.prod_sum (fun (j : Fin KX) (i : Fin KY) ↦ Λ i j)).symm
private lemma exists_pos_prodWeight {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) : ∃ f : Fin KX → Fin KY, 0 < prodWeight Λ f := by
  by_contra! hle0
  have h0 : ∑ f : Fin KX → Fin KY, prodWeight Λ f = 0 :=
    Finset.sum_eq_zero fun f _ ↦ le_antisymm (hle0 f) (prodWeight_nonneg hΛ f)
  linarith [sum_prodWeight hΛ]
private lemma eq_sum_prodWeight_binaryColMatrix {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    Λ = ∑ f : Fin KX → Fin KY, prodWeight Λ f • binaryColMatrix f := by
  rcases mem_colStochasticSet_iff.mp hΛ with ⟨_, hcol⟩; ext i₀ j₀; rw [Matrix.sum_apply]
  let g : Fin KX → Fin KY → ℝ :=
    fun j i ↦ if j = j₀ then (if i = i₀ then Λ i₀ j₀ else 0) else Λ i j
  have hprod : ∏ j : Fin KX, ∑ i : Fin KY, g j i = Λ i₀ j₀ := by
    have hinner (j : Fin KX) : ∑ i : Fin KY, g j i = if j = j₀ then Λ i₀ j₀ else 1 := by
      by_cases hj : j = j₀ <;> [subst hj; skip] <;> simp_all [g]
    simp_rw [hinner]; rw [Finset.prod_ite_eq']; simp
  rw [← hprod, Fintype.prod_sum g]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, prodWeight, binaryColMatrix, Matrix.of_apply, g]
  by_cases hf : i₀ = f j₀
  · rw [ite_eq_left hf, mul_one]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j₀ <;> [subst hj; skip] <;> simp_all
  · rw [ite_eq_right hf, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Ne.symm hf])
private lemma eq_binaryColMatrix_of_unique_pos_weight {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX))
    (f₀ : Fin KX → Fin KY) (huniq : ∀ f, 0 < prodWeight Λ f → f = f₀) :
    Λ = binaryColMatrix f₀ := by
  have hzero (f : Fin KX → Fin KY) (hf : f ≠ f₀) : prodWeight Λ f = 0 :=
    le_antisymm (not_lt.mp fun hpos ↦ hf (huniq f hpos)) (prodWeight_nonneg hΛ f)
  have h1 : prodWeight Λ f₀ = 1 := by
    have hs := sum_prodWeight hΛ
    rwa [Finset.sum_eq_single f₀ (fun f _ hf ↦ hzero f hf)
      (fun h ↦ absurd (Finset.mem_univ f₀) h)] at hs
  rw [eq_sum_prodWeight_binaryColMatrix hΛ,
    Finset.sum_eq_single f₀ (fun f _ hf ↦ by simp [hzero f hf])
      (fun h ↦ absurd (Finset.mem_univ f₀) h), h1, one_smul]
private lemma eq_of_prodWeight_sum_eq_bound {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) {val : (Fin KX → Fin KY) → ℝ} {M : ℝ}
    (hle : ∀ f, val f ≤ M) (hsum : ∑ f : Fin KX → Fin KY, prodWeight Λ f * val f = M)
    {f : Fin KX → Fin KY} (hpos : 0 < prodWeight Λ f) : val f = M := by
  have hgap : ∑ g : Fin KX → Fin KY, prodWeight Λ g * (M - val g) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prodWeight hΛ, one_mul, hsum,
      sub_self]
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ mul_nonneg (prodWeight_nonneg hΛ g)
    (sub_nonneg.mpr (hle g))).mp hgap f (Finset.mem_univ f)
  linarith [(mul_eq_zero.mp ht).resolve_left hpos.ne']
private lemma exists_unique_row_of_zeroOne_colStochastic {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (h01 : Λ ∈ zeroOneSet (Fin KY) (Fin KX))
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    ∃ f : Fin KX → Fin KY, Λ = binaryColMatrix f := by
  rcases mem_colStochasticSet_iff.mp hΛ with ⟨hnonneg, hcol⟩
  have hex (j : Fin KX) : ∃ i : Fin KY, Λ i j = 1 := by
    by_contra! hno; have hsum := hcol j
    simp [fun i ↦ (mem_zeroOneSet_iff.mp h01 i j).resolve_right (hno i)] at hsum
  choose f hf using hex; refine ⟨f, ?_⟩; ext i j; simp only [binaryColMatrix, Matrix.of_apply]
  by_cases hij : i = f j
  · rw [ite_eq_left hij, hij, hf j]
  · rw [ite_eq_right hij]
    have hsum := hcol j; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f j)), hf j] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k j).mp (by linarith) i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
private lemma normalizedBinaryCols_orthonormal {KY KX : ℕ} {r : Type*} [DecidableEq r]
    (f : Fin KX → Fin KY) (idx : r ↪ Fin KY) (hpos : ∀ a : r, 0 < fiberCard f (idx a)) :
    let V : Matrix (Fin KX) r ℝ :=
      Matrix.of fun j a ↦ (Real.sqrt (fiberCard f (idx a)))⁻¹ * binaryColMatrix f (idx a) j
    Vᵀ * V = 1 := by
  intro V; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl]
    have hp : (0 : ℝ) < (fiberCard f (idx a) : ℝ) := Nat.cast_pos.mpr (hpos a)
    have hterm (j : Fin KX) :
        (Real.sqrt (fiberCard f (idx a)))⁻¹ * binaryColMatrix f (idx a) j *
          ((Real.sqrt (fiberCard f (idx a)))⁻¹ * binaryColMatrix f (idx a) j) =
          ((Real.sqrt (fiberCard f (idx a)))⁻¹) ^ 2 * binaryColMatrix f (idx a) j := by
      have hb01 : binaryColMatrix f (idx a) j * binaryColMatrix f (idx a) j =
          binaryColMatrix f (idx a) j := by
        simp only [binaryColMatrix, Matrix.of_apply]; split_ifs <;> norm_num
      nlinarith
    simp_rw [hterm, ← Finset.mul_sum, rowSum_binaryColMatrix, inv_pow,
      Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · have hne : idx a ≠ idx b := idx.injective.ne h
    rw [ite_eq_right h]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hprod0 : binaryColMatrix f (idx a) j * binaryColMatrix f (idx b) j = 0 := by
      simp only [binaryColMatrix, Matrix.of_apply]; by_cases hj : idx a = f j
      · rw [ite_eq_left hj, ite_eq_right (hj ▸ hne.symm), mul_zero]
      · rw [ite_eq_right hj, zero_mul]
    linear_combination
      (Real.sqrt (fiberCard f (idx a)))⁻¹ * (Real.sqrt (fiberCard f (idx b)))⁻¹ * hprod0
private lemma nuclearNorm_binaryColMatrix {KY KX : ℕ} (f : Fin KX → Fin KY) :
    nuclearNorm (binaryColMatrix f) = ∑ i : Fin KY, Real.sqrt (fiberCard f i) := by
  let S := {i : Fin KY // 0 < fiberCard f i}; let idx : S ↪ Fin KY := Function.Embedding.subtype _
  let U : Matrix (Fin KY) S ℝ := Matrix.of fun k i ↦ if k = i.1 then 1 else 0
  let V : Matrix (Fin KX) S ℝ :=
    Matrix.of fun j i ↦ (Real.sqrt (fiberCard f (idx i)))⁻¹ * binaryColMatrix f (idx i) j
  let σ : S → ℝ := fun i ↦ Real.sqrt (fiberCard f i.1); have hU : Uᵀ * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, Finset.sum_eq_single a.1]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = a.1 <;> [subst hk; skip] <;>
        simp [*, show a.1 ≠ b.1 from fun hv ↦ h (Subtype.ext hv)]
  have hV : Vᵀ * V = 1 := normalizedBinaryCols_orthonormal f idx fun a ↦ a.2
  have hsvd : binaryColMatrix f = U * Matrix.diagonal σ * Vᵀ := by
    ext k j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U, V, σ, Matrix.of_apply]
    by_cases hk : 0 < fiberCard f k
    · have hrt_ne : Real.sqrt (fiberCard f k) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · have hidx : idx ⟨k, hk⟩ = k := rfl; rw [hidx]; simp only [ite_true, one_mul]
        field_simp [hrt_ne]
      · intro i _ hi; simp [show k ≠ i.1 from fun hv ↦ hi (Subtype.ext hv.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hfk : k ≠ f j := fun heq ↦
        hk (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩⟩)
      rw [show binaryColMatrix f k j = 0 by simp [binaryColMatrix, hfk]]
      exact (Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 from fun hv ↦ hk (hv ▸ i.2)]).symm
  rw [hsvd, nuclearNorm_of_svd hU hV (fun _ ↦ Real.sqrt_nonneg _)]; classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin KY ↦ 0 < fiberCard f i)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin KY ↦ ¬ 0 < fiberCard f i),
      Real.sqrt (fiberCard f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hc0 : fiberCard f i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
      rw [hc0]; simp
  rw [hzero, add_zero]; exact Finset.sum_bij (fun (i : S) _ ↦ i.1)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
private lemma sum_sq_fiberCard_ge {KY KX : ℕ} (f : Fin KX → Fin KY) :
    (KX : ℝ) ≤ ∑ i : Fin KY, (fiberCard f i : ℝ) ^ 2 ∧
      (∑ i : Fin KY, (fiberCard f i : ℝ) ^ 2 = KX ↔ Function.Injective f) := by
  have hnat_le (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa only [sq, ← Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self n)
  have hsum : (KX : ℝ) = ∑ i : Fin KY, (fiberCard f i : ℝ) := by
    exact_mod_cast (sum_fiberCard f).symm
  rw [injective_iff_fiberCard_le_one]
  refine ⟨hsum ▸ Finset.sum_le_sum fun i _ ↦ hnat_le (fiberCard f i), fun heq i ↦ ?_, fun hle ↦ ?_⟩
  · have hdiff : ∑ k : Fin KY, ((fiberCard f k : ℝ) ^ 2 - (fiberCard f k : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, heq, hsum, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hnat_le (fiberCard f k))).mp hdiff i (Finset.mem_univ i)
    have hnat : fiberCard f i * fiberCard f i = fiberCard f i := by
      exact_mod_cast (by linarith [sq (fiberCard f i : ℝ)] :
        (fiberCard f i : ℝ) * (fiberCard f i : ℝ) = (fiberCard f i : ℝ))
    nlinarith
  · rw [hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hle i; interval_cases fiberCard f i <;> norm_num
private lemma nuclearNorm_binaryColMatrix_le_and_eq_iff {KY KX : ℕ} (f : Fin KX → Fin KY) :
    nuclearNorm (binaryColMatrix f) ≤ KX ∧
      (nuclearNorm (binaryColMatrix f) = KX ↔ Function.Injective f) := by
  have hsqrt_le (n : ℕ) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
    exact Real.sqrt_le_sqrt (by
      simpa only [sq, ← Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self n))
  have hsum : (KX : ℝ) = ∑ i : Fin KY, (fiberCard f i : ℝ) := by
    exact_mod_cast (sum_fiberCard f).symm
  rw [nuclearNorm_binaryColMatrix, injective_iff_fiberCard_le_one]
  refine ⟨hsum ▸ Finset.sum_le_sum fun i _ ↦ hsqrt_le (fiberCard f i), fun heq i ↦ ?_, fun hle ↦ ?_⟩
  · have hdiff : ∑ k : Fin KY, ((fiberCard f k : ℝ) - Real.sqrt (fiberCard f k)) = 0 := by
      rw [Finset.sum_sub_distrib, ← hsum, heq, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hsqrt_le (fiberCard f k))).mp hdiff i (Finset.mem_univ i)
    have hsq := congrArg (· ^ 2) (sub_eq_zero.mp hi0).symm
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hnat : fiberCard f i = fiberCard f i * fiberCard f i := by
      exact_mod_cast (by linarith [sq (fiberCard f i : ℝ)] :
        (fiberCard f i : ℝ) = (fiberCard f i : ℝ) * (fiberCard f i : ℝ))
    nlinarith
  · rw [hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hle i; interval_cases fiberCard f i <;> simp
end ProductSimplex

/-! ### 5. Schatten-1 Upper Bounds, Maximizers (`KY ≥ KX`), and Minimizers -/
section SchattenExtrema
private lemma nuclearNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    nuclearNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, nuclearNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (nuclearNorm_add_le (f a) _).trans (add_le_add_right ih _)
/-- Every column-stochastic `n × m` matrix has Schatten-1 norm at most `m`. -/
theorem nuclearNorm_le_of_mem_colStochasticSet {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A ∈ colStochasticSet (Fin n) (Fin m)) : nuclearNorm A ≤ m := by
  calc nuclearNorm A
      = nuclearNorm (∑ f : Fin m → Fin n, prodWeight A f • binaryColMatrix f) :=
        congrArg nuclearNorm (eq_sum_prodWeight_binaryColMatrix hA)
    _ ≤ ∑ f : Fin m → Fin n, prodWeight A f * nuclearNorm (binaryColMatrix f) :=
        (nuclearNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun f _ ↦ by
          rw [nuclearNorm_smul, abs_of_nonneg (prodWeight_nonneg hA f)])
    _ ≤ ∑ f : Fin m → Fin n, prodWeight A f * (m : ℝ) :=
        Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left
          (nuclearNorm_binaryColMatrix_le_and_eq_iff f).1 (prodWeight_nonneg hA f)
    _ = m := by rw [← Finset.sum_mul, sum_prodWeight hA, one_mul]
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_sq_le_col_of_mem_colStochasticSet {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A ∈ colStochasticSet (Fin n) (Fin m)) :
    ‖A‖ ^ 2 ≤ m ∧ (‖A‖ ^ 2 = m ↔ A ∈ zeroOneSet (Fin n) (Fin m)) := by
  rcases mem_colStochasticSet_iff.mp hA with ⟨hnonneg, hcol⟩
  have hle1 (i : Fin n) (j : Fin m) : A i j ≤ 1 :=
    (hcol j) ▸ Finset.single_le_sum (fun k _ ↦ hnonneg k j) (Finset.mem_univ i)
  have hsq_le (i : Fin n) (j : Fin m) : A i j ^ 2 ≤ A i j := by nlinarith [hnonneg i j, hle1 i j]
  have hfrob : ‖A‖ ^ 2 = ∑ j : Fin m, ∑ i : Fin n, A i j ^ 2 := by
    rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hm : (m : ℝ) = ∑ j : Fin m, ∑ i : Fin n, A i j := by simp [hcol]
  refine ⟨by
      rw [hfrob, hm]; exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun i _ ↦ hsq_le i _, ?_⟩
  rw [hfrob, hm, mem_zeroOneSet_iff]
  refine ⟨fun heq i j ↦ ?_, fun h01 ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ by rcases h01 i j with h0 | h1 <;> [simp [h0]; simp [h1]]⟩
  have hdiff : ∑ b : Fin m, ∑ a : Fin n, (A a b - A a b ^ 2) = 0 := by
    simp_rw [Finset.sum_sub_distrib]; linarith
  have hcol0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (hsq_le a b)).mp hdiff j (Finset.mem_univ j)
  have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    sub_nonneg.mpr (hsq_le a j)).mp hcol0 i (Finset.mem_univ i)
  exact (mul_eq_zero.mp (show A i j * (A i j - 1) = 0 by linarith)).imp id sub_eq_zero.mp
/-- Rank–Frobenius upper bound on column-stochastic `n × m` matrices: `nuclearNorm A ≤ √(n * m)`. -/
theorem nuclearNorm_le_sqrt_mul_of_mem_colStochasticSet {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A ∈ colStochasticSet (Fin n) (Fin m)) :
    nuclearNorm A ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) := by
  open scoped Matrix.Norms.Frobenius in
  have hr : (A.rank : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
  have hf : ‖A‖ ≤ Real.sqrt (m : ℝ) := (Real.sqrt_sq (norm_nonneg A)) ▸
      Real.sqrt_le_sqrt (frobenius_sq_le_col_of_mem_colStochasticSet hA).1
  calc nuclearNorm A ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ := nuclearNorm_le_sqrt_rank_mul_frobenius A
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) := by gcongr
    _ = Real.sqrt ((n : ℝ) * (m : ℝ)) := (Real.sqrt_mul (Nat.cast_nonneg n) (m : ℝ)).symm
/-- When `n < m`, every column-stochastic `n × m` matrix satisfies `nuclearNorm A < m` strictly. -/
theorem nuclearNorm_lt_col_of_lt {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hnm : n < m) (hA : A ∈ colStochasticSet (Fin n) (Fin m)) : nuclearNorm A < m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hnm)
  have hlt : (n : ℝ) * (m : ℝ) < (m : ℝ) ^ 2 := by
    have : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
    nlinarith
  exact (nuclearNorm_le_sqrt_mul_of_mem_colStochasticSet hA).trans_lt
    ((Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq (Real.sqrt_sq hm_pos.le))
/-- Concrete `Fin 2 × Fin 3` counterexample showing no column-stochastic `2 × 3` matrix attains
Schatten-1 norm `3`. -/
theorem not_exists_colStochastic_nuclearNorm_eq_three_fin2_fin3 :
    (colStochasticSet (Fin 2) (Fin 3)).Nonempty ∧
      ¬ ∃ A ∈ colStochasticSet (Fin 2) (Fin 3), nuclearNorm A = 3 := by
  refine ⟨⟨_, uniform_mem_colStochasticSet 2 (Fin 3)⟩, fun ⟨A, hA, h3⟩ ↦ ?_⟩
  have hlt := nuclearNorm_lt_col_of_lt (by omega : 2 < 3) hA; norm_num [h3] at hlt
/-- If `Λ ∈ colStochasticSet (Fin KY) (Fin KX)` yields a `KX × KX` permutation matrix after row
deletion, then `nuclearNorm Λ = KX`. -/
theorem nuclearNorm_eq_of_hasPermSubmatrixOfRowDeletion {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX))
    (hP : HasPermSubmatrixOfRowDeletion Λ) : nuclearNorm Λ = KX := by
  obtain ⟨f, hf⟩ := (hasPermSubmatrixOfRowDeletion_iff_exists_embedding hΛ).mp hP
  rw [show Λ = binaryColMatrix f by ext i j; exact hf i j]
  exact (nuclearNorm_binaryColMatrix_le_and_eq_iff f).2.mpr f.injective
/-- For `KX ≤ KY`, the maximum of `Matrix.nuclearNorm` on `colStochasticSet (Fin KY) (Fin KX)` is
`KX`. -/
theorem isGreatest_nuclearNorm_colStochasticSet_of_le {KY KX : ℕ} (hle : KX ≤ KY) :
    IsGreatest (nuclearNorm '' colStochasticSet (Fin KY) (Fin KX)) (KX : ℝ) := by
  let e : Fin KX ↪ Fin KY := Fin.castLEEmb hle; have hmem := binaryColMatrix_mem_colStochasticSet e
  have hP := (hasPermSubmatrixOfRowDeletion_iff_exists_embedding hmem).mpr ⟨e, fun _ _ ↦ rfl⟩
  exact ⟨⟨binaryColMatrix e, hmem, nuclearNorm_eq_of_hasPermSubmatrixOfRowDeletion hmem hP⟩,
    fun _ ⟨A, hA, h⟩ ↦ h ▸ nuclearNorm_le_of_mem_colStochasticSet hA⟩
/-- Complete characterization of column-stochastic matrices attaining `nuclearNorm Λ = KX`:
equality holds if and only if `HasPermSubmatrixOfRowDeletion Λ`. -/
theorem nuclearNorm_eq_col_iff_hasPermSubmatrixOfRowDeletion {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    nuclearNorm Λ = KX ↔ HasPermSubmatrixOfRowDeletion Λ := by
  refine ⟨fun hnn ↦ ?_, nuclearNorm_eq_of_hasPermSubmatrixOfRowDeletion hΛ⟩
  rcases Nat.eq_zero_or_pos KX with rfl | hKX
  · refine ⟨Function.Embedding.ofIsEmpty, isPermMatrix_iff_exists_perm.mpr ⟨1, ?_⟩⟩
    ext i; exact Fin.elim0 i
  · open scoped Matrix.Norms.Frobenius in
    have hKX_pos : (0 : ℝ) < (KX : ℝ) := Nat.cast_pos.mpr hKX
    have hr_le : (Λ.rank : ℝ) ≤ (KX : ℝ) := by
      exact_mod_cast (by simpa only [Fintype.card_fin] using Λ.rank_le_card_width)
    obtain ⟨hf_le, hf_iff⟩ := frobenius_sq_le_col_of_mem_colStochasticSet hΛ
    have hbound : (KX : ℝ) ^ 2 ≤ (Λ.rank : ℝ) * ‖Λ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ hKX_pos.le (hnn ▸ nuclearNorm_le_sqrt_rank_mul_frobenius Λ) 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have hf_eq : ‖Λ‖ ^ 2 = KX := le_antisymm hf_le (by nlinarith)
    obtain ⟨f, rfl⟩ := exists_unique_row_of_zeroOne_colStochastic (hf_iff.mp hf_eq) hΛ
    exact (hasPermSubmatrixOfRowDeletion_iff_exists_embedding hΛ).mpr
      ⟨⟨f, (nuclearNorm_binaryColMatrix_le_and_eq_iff f).2.mp hnn⟩, fun _ _ ↦ rfl⟩
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_sq_eq_div_add_sum_sq_sub {KY KX : ℕ} (hKY : 1 ≤ KY)
    {A : Matrix (Fin KY) (Fin KX) ℝ} (hA : A ∈ colStochasticSet (Fin KY) (Fin KX)) :
    ‖A‖ ^ 2 = (KX : ℝ) / (KY : ℝ) + ∑ j : Fin KX, ∑ i : Fin KY, (A i j - (KY : ℝ)⁻¹) ^ 2 := by
  have hKY_ne : (KY : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases mem_colStochasticSet_iff.mp hA with ⟨_, hcol⟩
  have hfrob : ‖A‖ ^ 2 = ∑ j : Fin KX, ∑ i : Fin KY, A i j ^ 2 := by
    rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hcol_dev (j : Fin KX) :
      ∑ i : Fin KY, (A i j - (KY : ℝ)⁻¹) ^ 2 = (∑ i : Fin KY, A i j ^ 2) - (KY : ℝ)⁻¹ := by
    calc ∑ i : Fin KY, (A i j - (KY : ℝ)⁻¹) ^ 2
        = (∑ i : Fin KY, A i j ^ 2) - 2 * (KY : ℝ)⁻¹ * (∑ i : Fin KY, A i j) +
            (KY : ℝ) * ((KY : ℝ)⁻¹) ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
          have : ∑ x : Fin KY, 2 * A x j * (KY : ℝ)⁻¹ = 2 * (KY : ℝ)⁻¹ * ∑ x : Fin KY, A x j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this]
      _ = (∑ i : Fin KY, A i j ^ 2) - (KY : ℝ)⁻¹ := by rw [hcol j]; field_simp [hKY_ne]; ring
  simp_rw [hfrob, hcol_dev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]; ring
/-- For `1 ≤ KY`, every column-stochastic `KY × KX` matrix has Schatten-1 norm at least
`√(KX / KY)`. -/
theorem sqrt_div_le_nuclearNorm_of_mem_colStochasticSet {KY KX : ℕ} (hKY : 1 ≤ KY)
    {A : Matrix (Fin KY) (Fin KX) ℝ} (hA : A ∈ colStochasticSet (Fin KY) (Fin KX)) :
    Real.sqrt ((KX : ℝ) / (KY : ℝ)) ≤ nuclearNorm A := by
  open scoped Matrix.Norms.Frobenius in
  refine (le_of_sq_le_sq ?_ (norm_nonneg A)).trans (frobenius_norm_le_nuclearNorm A)
  rw [Real.sq_sqrt (by positivity), frobenius_sq_eq_div_add_sum_sq_sub hKY hA]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For `1 ≤ KY`, `A ∈ colStochasticSet (Fin KY) (Fin KX)` attains `nuclearNorm A = √(KX / KY)`
if and only if `∀ i j, A i j = (KY : ℝ)⁻¹`. -/
theorem nuclearNorm_eq_sqrt_div_iff_uniform {KY KX : ℕ} (hKY : 1 ≤ KY)
    {A : Matrix (Fin KY) (Fin KX) ℝ} (hA : A ∈ colStochasticSet (Fin KY) (Fin KX)) :
    nuclearNorm A = Real.sqrt ((KX : ℝ) / (KY : ℝ)) ↔ ∀ i j, A i j = (KY : ℝ)⁻¹ := by
  have hKY_ne : (KY : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); constructor
  · intro heq i j; open scoped Matrix.Norms.Frobenius in
    have hsq_le : ‖A‖ ^ 2 ≤ (KX : ℝ) / (KY : ℝ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg A) (frobenius_norm_le_nuclearNorm A) 2
      rwa [heq, Real.sq_sqrt (by positivity)] at h1
    have hdev_zero : ∑ b : Fin KX, ∑ a : Fin KY, (A a b - (KY : ℝ)⁻¹) ^ 2 = 0 :=
      le_antisymm (by linarith [frobenius_sq_eq_div_add_sum_sq_sub hKY hA])
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcol0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hdev_zero j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp hcol0 i (Finset.mem_univ i)))
  · intro hunif
    have hvec : A = Matrix.vecMulVec (fun _ : Fin KY ↦ (KY : ℝ)⁻¹) (fun _ : Fin KX ↦ (1 : ℝ)) := by
      ext i j; simp [Matrix.vecMulVec_apply, hunif i j]
    have hu : ‖WithLp.toLp 2 (fun _ : Fin KY ↦ (KY : ℝ)⁻¹)‖ = Real.sqrt ((KY : ℝ)⁻¹) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.sq_sqrt (by positivity)]
      simp only [RCLike.inner_apply, conj_trivial, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hKY_ne]
    have hv : ‖WithLp.toLp 2 (fun _ : Fin KX ↦ (1 : ℝ))‖ = Real.sqrt (KX : ℝ) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.sq_sqrt (Nat.cast_nonneg KX)]; simp
    rw [hvec, nuclearNorm_vecMulVec, hu, hv, ← Real.sqrt_mul (by positivity), inv_mul_eq_div]
/-- General rectangular Schatten-1 minimum: for `1 ≤ KY`, the least value of `Matrix.nuclearNorm`
on `colStochasticSet (Fin KY) (Fin KX)` is `√(KX / KY)`. -/
theorem isLeast_nuclearNorm_colStochasticSet {KY KX : ℕ} (hKY : 1 ≤ KY) :
    IsLeast (nuclearNorm '' colStochasticSet (Fin KY) (Fin KX))
      (Real.sqrt ((KX : ℝ) / (KY : ℝ))) := by
  have : NeZero KY := ⟨by omega⟩
  let U : Matrix (Fin KY) (Fin KX) ℝ := (KY : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1
  have hU_mem : U ∈ colStochasticSet (Fin KY) (Fin KX) := uniform_mem_colStochasticSet KY (Fin KX)
  exact ⟨⟨U, hU_mem, (nuclearNorm_eq_sqrt_div_iff_uniform hKY hU_mem).mpr fun _ _ ↦ by simp [U]⟩,
    fun _ ⟨A, hA, h⟩ ↦ h ▸ sqrt_div_le_nuclearNorm_of_mem_colStochasticSet hKY hA⟩
/-- For `1 ≤ KY`, `A ∈ colStochasticSet (Fin KY) (Fin KX)` minimizes `Matrix.nuclearNorm` on
`colStochasticSet (Fin KY) (Fin KX)` iff `∀ i j, A i j = (KY : ℝ)⁻¹`. -/
theorem isMinOn_nuclearNorm_colStochasticSet_iff {KY KX : ℕ} (hKY : 1 ≤ KY)
    {A : Matrix (Fin KY) (Fin KX) ℝ} (hA : A ∈ colStochasticSet (Fin KY) (Fin KX)) :
    IsMinOn nuclearNorm (colStochasticSet (Fin KY) (Fin KX)) A ↔ ∀ i j, A i j = (KY : ℝ)⁻¹ := by
  obtain ⟨⟨U, hU_mem, hU_val⟩, hleast⟩ := isLeast_nuclearNorm_colStochasticSet (KX := KX) hKY
  rw [← nuclearNorm_eq_sqrt_div_iff_uniform hKY hA]
  exact ⟨fun hmin ↦ le_antisymm (hU_val ▸ hmin hU_mem) (hleast ⟨A, hA, rfl⟩),
    fun heq B hB ↦ heq.symm ▸ hleast ⟨B, hB, rfl⟩⟩
/-- Square Schatten-1 minimum: for `1 ≤ K`, the least value of `Matrix.nuclearNorm` on
`colStochasticSet (Fin K) (Fin K)` is `1`. -/
theorem isLeast_nuclearNorm_colStochasticSet_same {K : ℕ} (hK : 1 ≤ K) :
    IsLeast (nuclearNorm '' colStochasticSet (Fin K) (Fin K)) 1 := by
  have hval : Real.sqrt ((K : ℝ) / (K : ℝ)) = 1 := by
    rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.sqrt_one]
  exact hval ▸ isLeast_nuclearNorm_colStochasticSet hK
/-- Concrete `Fin 4 × Fin 2` rectangular witness showing the minimum Schatten-1 norm on
`colStochasticSet (Fin 4) (Fin 2)` is `√2 / 2 ≠ 1`. -/
theorem uniform_fin4_fin2_nuclearNorm_eq :
    let U : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)⁻¹
    U ∈ colStochasticSet (Fin 4) (Fin 2) ∧ nuclearNorm U = Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≠ 1 ∧
      IsLeast (nuclearNorm '' colStochasticSet (Fin 4) (Fin 2)) (Real.sqrt 2 / 2) := by
  intro U; have hU_mem : U ∈ colStochasticSet (Fin 4) (Fin 2) := by
    convert uniform_mem_colStochasticSet 4 (Fin 2) using 1; ext i j; simp [U]
  have hval : Real.sqrt ((2 : ℝ) / (4 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [show (2 : ℝ) / (4 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hne : Real.sqrt 2 / 2 ≠ 1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) (show Real.sqrt 2 = 2 by linarith)
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  exact ⟨hU_mem, hval ▸ (nuclearNorm_eq_sqrt_div_iff_uniform (by omega) hU_mem).mpr fun _ _ ↦ rfl,
    hne, hval ▸ isLeast_nuclearNorm_colStochasticSet (by omega)⟩
end SchattenExtrema

/-! ### 6. Average Row Variance Minimizers and `KY ≥ KX` Maximizers -/
section VarianceExtrema
/-- For `1 ≤ KY` and `2 ≤ KX`, `avgRowVariance Λ = 0` holds iff all columns of `Λ` are equal. -/
theorem avgRowVariance_eq_zero_iff_col_eq {KY KX : ℕ} {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hKY : 1 ≤ KY) (hKX : 2 ≤ KX) :
    avgRowVariance Λ = 0 ↔ ∀ j₁ j₂ : Fin KX, Λ.col j₁ = Λ.col j₂ := by
  have hKY_ne : (KY : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKX1 : 1 < KX := by omega
  rw [avgRowVariance_def, mul_eq_zero, inv_eq_zero]
  simp only [hKY_ne, false_or,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ rowSampleVariance_nonneg Λ hKX1 i,
    Finset.mem_univ, true_implies, rowSampleVariance_eq_zero_iff hKX1]
  exact ⟨fun h j₁ j₂ ↦ funext fun i ↦ h i j₁ j₂, fun h i j₁ j₂ ↦ congrFun (h j₁ j₂) i⟩
/-- For `1 ≤ KY` and `2 ≤ KX`, the least value of `Matrix.avgRowVariance` on
`colStochasticSet (Fin KY) (Fin KX)` is `0`. -/
theorem isLeast_avgRowVariance_colStochasticSet {KY KX : ℕ} (hKY : 1 ≤ KY) (hKX : 2 ≤ KX) :
    IsLeast (avgRowVariance '' colStochasticSet (Fin KY) (Fin KX)) 0 := by
  have : NeZero KY := ⟨by omega⟩
  let U : Matrix (Fin KY) (Fin KX) ℝ := (KY : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1
  have hU_mem : U ∈ colStochasticSet (Fin KY) (Fin KX) := uniform_mem_colStochasticSet KY (Fin KX)
  exact ⟨⟨U, hU_mem, (avgRowVariance_eq_zero_iff_col_eq hKY hKX).mpr fun _ _ ↦ rfl⟩,
    fun _ ⟨A, _, hA⟩ ↦ hA ▸ avgRowVariance_nonneg A (by omega)⟩
private lemma mul_avgRowVariance_binaryColMatrix {KY KX : ℕ} (hKY : 1 ≤ KY) (hKX : 1 < KX)
    (f : Fin KX → Fin KY) :
    ((KX : ℝ) - 1) * (KY : ℝ) * avgRowVariance (binaryColMatrix f) =
      (KX : ℝ) - (KX : ℝ)⁻¹ * ∑ i : Fin KY, (fiberCard f i : ℝ) ^ 2 := by
  rw [mul_avgRowVariance_eq (binaryColMatrix f) hKY hKX]
  have hentry (i : Fin KY) (j : Fin KX) : binaryColMatrix f i j ^ 2 = binaryColMatrix f i j := by
    simp only [binaryColMatrix, Matrix.of_apply]; split_ifs <;> norm_num
  have hsq : ∑ i : Fin KY, ∑ j : Fin KX, binaryColMatrix f i j ^ 2 = (KX : ℝ) := by
    simp_rw [hentry, rowSum_binaryColMatrix]; exact_mod_cast sum_fiberCard f
  simp_rw [hsq, rowSum_binaryColMatrix]
private lemma avgRowVariance_binaryColMatrix_eq_zero_of_centered_eq {KY KX : ℕ} (hKX : 1 < KX)
    {f g : Fin KX → Fin KY} (hfg : f ≠ g)
    (hcent : ∀ i j, centeredEntry i j (binaryColMatrix f) =
      centeredEntry i j (binaryColMatrix g)) :
    avgRowVariance (binaryColMatrix f) = 0 := by
  have hex : ∃ j₀ : Fin KX, f j₀ ≠ g j₀ := by by_contra! hall; exact hfg (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex; let i₀ := f j₀; have hf_all (j : Fin KX) : f j = i₀ := by
    have h1 := hcent i₀ j; have h2 := hcent i₀ j₀
    change binaryColMatrix f i₀ j - rowMean (binaryColMatrix f) i₀ =
      binaryColMatrix g i₀ j - rowMean (binaryColMatrix g) i₀ at h1
    change binaryColMatrix f i₀ j₀ - rowMean (binaryColMatrix f) i₀ =
      binaryColMatrix g i₀ j₀ - rowMean (binaryColMatrix g) i₀ at h2
    have hj₀_val : binaryColMatrix f i₀ j₀ - binaryColMatrix g i₀ j₀ = 1 := by
      simp [binaryColMatrix, i₀, hj₀]
    by_contra hne; have hf0 : binaryColMatrix f i₀ j = 0 := by simp [binaryColMatrix, Ne.symm hne]
    have hg0 := (mem_colStochasticSet_iff.mp (binaryColMatrix_mem_colStochasticSet g)).1 i₀ j
    linarith
  rw [avgRowVariance_def]
  suffices ∀ i : Fin KY, rowSampleVariance (binaryColMatrix f) i = 0 by simp [this]
  intro i; rw [rowSampleVariance_eq_zero_iff hKX i]; intro j₁ j₂
  simp [binaryColMatrix, hf_all j₁, hf_all j₂]
private lemma avgRowVariance_le_and_eq_binary_of_mem_colStochasticSet {KY KX : ℕ}
    (hKY : 1 ≤ KY) (hKX : 1 < KX) {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) {M : ℝ}
    (hM : ∀ f : Fin KX → Fin KY, avgRowVariance (binaryColMatrix f) ≤ M) :
    avgRowVariance Λ ≤ M ∧ ((KY = 1 ∨ 0 < M) → avgRowVariance Λ = M →
        ∃ f : Fin KX → Fin KY, Λ = binaryColMatrix f ∧ avgRowVariance (binaryColMatrix f) = M) := by
  have hKY_pos : (0 : ℝ) < (KY : ℝ) := Nat.cast_pos.mpr hKY
  have h1 : (1 : ℝ) < (KX : ℝ) := by exact_mod_cast hKX
  set c := (KY : ℝ)⁻¹ * ((KX : ℝ) - 1)⁻¹
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr hKY_pos) (inv_pos.mpr (by linarith))
  set D := ∑ i : Fin KY, ∑ j : Fin KX, ∑ f : Fin KX → Fin KY,
    prodWeight Λ f * (centeredEntry i j (binaryColMatrix f) - centeredEntry i j Λ) ^ 2
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun f _ ↦
      mul_nonneg (prodWeight_nonneg hΛ f) (sq_nonneg _)
  have hdef : (∑ f : Fin KX → Fin KY, prodWeight Λ f * avgRowVariance (binaryColMatrix f)) -
      avgRowVariance Λ = c * D := by
    have hpt (i : Fin KY) (j : Fin KX) :
        (∑ f : Fin KX → Fin KY, prodWeight Λ f * (centeredEntry i j (binaryColMatrix f)) ^ 2) -
          (centeredEntry i j Λ) ^ 2 =
        ∑ f : Fin KX → Fin KY, prodWeight Λ f *
          (centeredEntry i j (binaryColMatrix f) - centeredEntry i j Λ) ^ 2 := by
      have hlin : centeredEntry i j Λ =
          ∑ f : Fin KX → Fin KY, prodWeight Λ f * centeredEntry i j (binaryColMatrix f) := by
        conv_lhs => rw [eq_sum_prodWeight_binaryColMatrix hΛ]
        simp only [map_sum, map_smul, smul_eq_mul]
      set μ := centeredEntry i j Λ
      rw [show (∑ f, prodWeight Λ f * (centeredEntry i j (binaryColMatrix f)) ^ 2) - μ ^ 2 =
          (∑ f, prodWeight Λ f * (centeredEntry i j (binaryColMatrix f)) ^ 2) -
          2 * μ * μ + μ ^ 2 * 1 by ring, ← sum_prodWeight hΛ]; nth_rw 2 [hlin]
      simp only [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexp (A : Matrix (Fin KY) (Fin KX) ℝ) :
        avgRowVariance A = c * ∑ i : Fin KY, ∑ j : Fin KX, (centeredEntry i j A) ^ 2 := by
      simp only [avgRowVariance_def, rowSampleVariance_def, ← Finset.mul_sum, mul_assoc, c]; rfl
    have hsum_lhs : ∑ f : Fin KX → Fin KY, prodWeight Λ f * avgRowVariance (binaryColMatrix f) =
        c * ∑ i : Fin KY, ∑ j : Fin KX, ∑ f : Fin KX → Fin KY,
          prodWeight Λ f * (centeredEntry i j (binaryColMatrix f)) ^ 2 := by
      calc ∑ f : Fin KX → Fin KY, prodWeight Λ f * avgRowVariance (binaryColMatrix f)
          = ∑ f, ∑ i, ∑ j, c * (prodWeight Λ f * (centeredEntry i j (binaryColMatrix f)) ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [hexp]; simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i, ∑ j, ∑ f, c * (prodWeight Λ f * (centeredEntry i j (binaryColMatrix f)) ^ 2) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by simp only [Finset.mul_sum]
    rw [hsum_lhs, hexp Λ, ← mul_sub]
    refine congrArg (c * ·) ?_; simp_rw [← Finset.sum_sub_distrib, hpt]; rfl
  have hsum_le : ∑ f : Fin KX → Fin KY, prodWeight Λ f * avgRowVariance (binaryColMatrix f) ≤ M :=
    (Finset.sum_le_sum fun f _ ↦
      mul_le_mul_of_nonneg_left (hM f) (prodWeight_nonneg hΛ f)).trans_eq
      (by rw [← Finset.sum_mul, sum_prodWeight hΛ, one_mul])
  refine ⟨by nlinarith [mul_nonneg hc_pos.le hD_nonneg], fun hM_pos heq ↦ ?_⟩
  have hD0 : D = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc_pos) hD_nonneg
  have hsum_eq : ∑ f : Fin KX → Fin KY, prodWeight Λ f * avgRowVariance (binaryColMatrix f) = M :=
    by rw [hD0, mul_zero] at hdef; linarith
  have hf_opt (f : Fin KX → Fin KY) (hpos : 0 < prodWeight Λ f) :=
    eq_of_prodWeight_sum_eq_bound hΛ hM hsum_eq hpos
  have hcent_eq (f : Fin KX → Fin KY) (hpos : 0 < prodWeight Λ f) (i : Fin KY) (j : Fin KX) :
      centeredEntry i j (binaryColMatrix f) = centeredEntry i j Λ := by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun g _ ↦ mul_nonneg (prodWeight_nonneg hΛ g) (sq_nonneg _)).mp hD0 i
        (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun g _ ↦
      mul_nonneg (prodWeight_nonneg hΛ g) (sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
    have hf0 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦
      mul_nonneg (prodWeight_nonneg hΛ g) (sq_nonneg _)).mp hj0 f (Finset.mem_univ f)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hf0).resolve_left hpos.ne'))
  obtain ⟨f₁, hf₁_pos⟩ := exists_pos_prodWeight hΛ
  have huniq (f : Fin KX → Fin KY) (hf_pos : 0 < prodWeight Λ f) : f = f₁ := by
    rcases hM_pos with rfl | hMp
    · funext j; exact Subsingleton.elim _ _
    · by_contra hne
      have hv0 := avgRowVariance_binaryColMatrix_eq_zero_of_centered_eq hKX hne
        fun i j ↦ (hcent_eq f hf_pos i j).trans (hcent_eq f₁ hf₁_pos i j).symm
      linarith [hf_opt f hf_pos]
  exact ⟨f₁, eq_binaryColMatrix_of_unique_pos_weight hΛ f₁ huniq, hf_opt f₁ hf₁_pos⟩
private lemma avgRowVariance_binaryColMatrix_le_inv {KY KX : ℕ} (hKY : 1 ≤ KY) (hKX : 2 ≤ KX)
    (f : Fin KX → Fin KY) :
    avgRowVariance (binaryColMatrix f) ≤ (KY : ℝ)⁻¹ ∧
      (avgRowVariance (binaryColMatrix f) = (KY : ℝ)⁻¹ ↔ Function.Injective f) := by
  have hKY_pos : (0 : ℝ) < (KY : ℝ) := Nat.cast_pos.mpr hKY
  have hKX_pos : (0 : ℝ) < (KX : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (2 : ℝ) ≤ (KX : ℝ) := by exact_mod_cast hKX
  have hsub_pos : (0 : ℝ) < (KX : ℝ) - 1 := by linarith
  have hmul := mul_avgRowVariance_binaryColMatrix hKY (by omega) f
  obtain ⟨hsum_ge, hinj⟩ := sum_sq_fiberCard_ge f
  have hdiv : 1 ≤ (KX : ℝ)⁻¹ * ∑ i : Fin KY, (fiberCard f i : ℝ) ^ 2 :=
    (inv_mul_cancel₀ hKX_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hKX_pos.le))
  have h1 : (KY : ℝ) * avgRowVariance (binaryColMatrix f) ≤ 1 :=
    le_of_mul_le_mul_left (by linarith) hsub_pos
  have hle : avgRowVariance (binaryColMatrix f) ≤ (KY : ℝ)⁻¹ := by
    calc avgRowVariance (binaryColMatrix f)
        = (KY : ℝ)⁻¹ * ((KY : ℝ) * avgRowVariance (binaryColMatrix f)) := by
          field_simp [hKY_pos.ne']
      _ ≤ (KY : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hKY_pos.le)
      _ = (KY : ℝ)⁻¹ := mul_one _
  rw [← hinj]; refine ⟨hle, fun heq ↦ ?_, fun hsq_eq ↦ ?_⟩
  · rw [heq, mul_inv_cancel_right₀ hKY_pos.ne'] at hmul
    have := congrArg ((KX : ℝ) * ·)
      (show (KX : ℝ)⁻¹ * ∑ k : Fin KY, (fiberCard f k : ℝ) ^ 2 = 1 by linarith)
    rwa [mul_inv_cancel_left₀ hKX_pos.ne', mul_one] at this
  · rw [hsq_eq, inv_mul_cancel₀ hKX_pos.ne'] at hmul
    exact mul_left_cancel₀ (mul_ne_zero hsub_pos.ne' hKY_pos.ne')
      (by rw [hmul, mul_assoc, mul_inv_cancel₀ hKY_pos.ne', mul_one])
/-- For `1 ≤ KY` and `2 ≤ KX`, every column-stochastic `KY × KX` matrix has average row variance at
most `(KY : ℝ)⁻¹`. -/
theorem avgRowVariance_le_inv_of_mem_colStochasticSet {KY KX : ℕ} (hKY : 1 ≤ KY) (hKX : 2 ≤ KX)
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    avgRowVariance Λ ≤ (KY : ℝ)⁻¹ :=
  (avgRowVariance_le_and_eq_binary_of_mem_colStochasticSet hKY (by omega) hΛ
    fun f ↦ (avgRowVariance_binaryColMatrix_le_inv hKY hKX f).1).1
/-- For `2 ≤ KX ≤ KY` and `Λ ∈ colStochasticSet (Fin KY) (Fin KX)`, `avgRowVariance Λ = (KY : ℝ)⁻¹`
holds iff `HasPermSubmatrixOfRowDeletion Λ`. -/
theorem avgRowVariance_eq_inv_iff_hasPermSubmatrixOfRowDeletion {KY KX : ℕ}
    (hKX : 2 ≤ KX) (hle : KX ≤ KY) {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    avgRowVariance Λ = (KY : ℝ)⁻¹ ↔ HasPermSubmatrixOfRowDeletion Λ := by
  have hKY : 1 ≤ KY := by omega
  have hKY_pos : (0 : ℝ) < (KY : ℝ) := Nat.cast_pos.mpr hKY
  rw [hasPermSubmatrixOfRowDeletion_iff_exists_embedding hΛ]
  refine ⟨fun heq ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨f, rfl, hf_eq⟩ := (avgRowVariance_le_and_eq_binary_of_mem_colStochasticSet hKY
      (by omega) hΛ fun g ↦ (avgRowVariance_binaryColMatrix_le_inv hKY hKX g).1).2
      (Or.inr (inv_pos.mpr hKY_pos)) heq
    exact ⟨⟨f, (avgRowVariance_binaryColMatrix_le_inv hKY hKX f).2.mp hf_eq⟩, fun _ _ ↦ rfl⟩
  · rw [show Λ = binaryColMatrix f by ext i j; exact hf i j]
    exact (avgRowVariance_binaryColMatrix_le_inv hKY hKX f).2.mpr f.injective
/-- Rectangular `2 ≤ KX ≤ KY` maximum of `Matrix.avgRowVariance` on
`colStochasticSet (Fin KY) (Fin KX)`. -/
theorem isGreatest_avgRowVariance_colStochasticSet_of_le {KY KX : ℕ}
    (hKX : 2 ≤ KX) (hle : KX ≤ KY) :
    IsGreatest (avgRowVariance '' colStochasticSet (Fin KY) (Fin KX)) (KY : ℝ)⁻¹ := by
  let f : Fin KX ↪ Fin KY := Fin.castLEEmb hle
  exact ⟨⟨binaryColMatrix f, binaryColMatrix_mem_colStochasticSet f,
      (avgRowVariance_binaryColMatrix_le_inv (by omega) hKX f).2.mpr f.injective⟩,
    fun _ ⟨A, hA, h⟩ ↦ h ▸ avgRowVariance_le_inv_of_mem_colStochasticSet (by omega) hKX hA⟩
/-- Square `2 ≤ KX` characterization of `Matrix.avgRowVariance` maximizers. -/
theorem avgRowVariance_eq_inv_iff_isPermMatrix {KX : ℕ} (hKX : 2 ≤ KX)
    {Λ : Matrix (Fin KX) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KX) (Fin KX)) :
    avgRowVariance Λ = (KX : ℝ)⁻¹ ↔ IsPermMatrix Λ :=
  (avgRowVariance_eq_inv_iff_hasPermSubmatrixOfRowDeletion hKX le_rfl hΛ).trans
    hasPermSubmatrixOfRowDeletion_same_iff
/-- Square `2 ≤ KX` maximum of `Matrix.avgRowVariance` on `colStochasticSet (Fin KX) (Fin KX)`. -/
theorem isGreatest_avgRowVariance_colStochasticSet_same {KX : ℕ} (hKX : 2 ≤ KX) :
    IsGreatest (avgRowVariance '' colStochasticSet (Fin KX) (Fin KX)) (KX : ℝ)⁻¹ :=
  isGreatest_avgRowVariance_colStochasticSet_of_le hKX le_rfl
end VarianceExtrema

/-! ### 7. Complete Resolution of the `KY < KX` Maximizer Conjectures -/
section BalancedConjectureResolution
/-- Balanced `(0, 1)` column-stochastic matrix predicate: entries in `{0, 1}`, column sums `1`, and
row sums `⌊KX / KY⌋` or `⌊KX / KY⌋ + 1`. -/
def IsBalancedBinaryColStochastic {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) : Prop :=
  Λ ∈ zeroOneSet (Fin KY) (Fin KX) ∧ Λ ∈ colStochasticSet (Fin KY) (Fin KX) ∧
    ∀ i : Fin KY, (∑ j : Fin KX, Λ i j = ((KX / KY : ℕ) : ℝ) ∨
      ∑ j : Fin KX, Λ i j = ((KX / KY + 1 : ℕ) : ℝ))
/-- Definitional expansion of `Matrix.IsBalancedBinaryColStochastic`. -/
theorem isBalancedBinaryColStochastic_def {KY KX : ℕ} (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    IsBalancedBinaryColStochastic Λ ↔
      Λ ∈ zeroOneSet (Fin KY) (Fin KX) ∧ Λ ∈ colStochasticSet (Fin KY) (Fin KX) ∧
        ∀ i : Fin KY, (∑ j : Fin KX, Λ i j = ((KX / KY : ℕ) : ℝ) ∨
          ∑ j : Fin KX, Λ i j = ((KX / KY + 1 : ℕ) : ℝ)) := Iff.rfl
@[grind =] theorem isBalancedBinaryColStochastic_iff {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} :
    IsBalancedBinaryColStochastic Λ ↔
      Λ ∈ zeroOneSet (Fin KY) (Fin KX) ∧ Λ ∈ colStochasticSet (Fin KY) (Fin KX) ∧
        ∀ i : Fin KY, (∑ j : Fin KX, Λ i j = ((KX / KY : ℕ) : ℝ) ∨
          ∑ j : Fin KX, Λ i j = ((KX / KY + 1 : ℕ) : ℝ)) := Iff.rfl
private def isBalancedCounts (KY KX : ℕ) (c : Fin KY → ℕ) : Prop :=
  ∀ i : Fin KY, c i = KX / KY ∨ c i = KX / KY + 1
private lemma binaryColMatrix_balanced_iff {KY KX : ℕ} (f : Fin KX → Fin KY) :
    IsBalancedBinaryColStochastic (binaryColMatrix f) ↔ isBalancedCounts KY KX (fiberCard f) := by
  rw [isBalancedBinaryColStochastic_iff]
  refine ⟨fun ⟨_, _, hrow⟩ i ↦ ?_, fun hbal ↦
    ⟨binaryColMatrix_mem_zeroOneSet f, binaryColMatrix_mem_colStochasticSet f, fun i ↦ ?_⟩⟩
  · have hi := hrow i; rw [rowSum_binaryColMatrix] at hi
    exact hi.imp (fun h ↦ Nat.cast_injective h) (fun h ↦ Nat.cast_injective h)
  · rw [rowSum_binaryColMatrix]; exact (hbal i).imp (congrArg Nat.cast) (congrArg Nat.cast)
private lemma isBalancedCounts_iff_gap {KY KX : ℕ} (hKY : 1 ≤ KY) {c : Fin KY → ℕ}
    (hc : ∑ i : Fin KY, c i = KX) :
    isBalancedCounts KY KX c ↔ ∀ i₁ i₂ : Fin KY, c i₂ ≤ c i₁ + 1 := by
  refine ⟨fun hbal i₁ i₂ ↦ by rcases hbal i₁ with h1 | h1 <;> rcases hbal i₂ with h2 | h2 <;> omega,
    fun hgap ↦ ?_⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ c ⟨⟨0, hKY⟩, Finset.mem_univ _⟩
  set a := c i₀; have ha_le (i : Fin KY) : a ≤ c i := hi₀ i (Finset.mem_univ i)
  have hle_a1 (i : Fin KY) : c i ≤ a + 1 := hgap i₀ i; by_cases hall : ∀ i : Fin KY, c i = a + 1
  · have hsum : KX = KY * (a + 1) := by
      rw [← hc, Finset.sum_congr rfl fun i _ ↦ hall i, Finset.sum_const, Finset.card_fin,
        smul_eq_mul]
    have hdiv : KX / KY = a + 1 := by rw [hsum, mul_comm, Nat.mul_div_cancel _ hKY]
    exact fun i ↦ Or.inl ((hall i).trans hdiv.symm)
  · push Not at hall; obtain ⟨i₁, hi₁⟩ := hall
    have hlt_sum : KX < KY * (a + 1) := by
      rw [← hc]; simpa [Finset.sum_const, Finset.card_fin] using
        Finset.sum_lt_sum (fun i _ ↦ hle_a1 i)
          ⟨i₁, Finset.mem_univ i₁, Nat.lt_of_le_of_ne (hle_a1 i₁) hi₁⟩
    have hge_sum : KY * a ≤ KX := by
      rw [← hc]; simpa [Finset.sum_const, Finset.card_fin] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ha_le i
    have hdiv : KX / KY = a := by
      have hdm := Nat.div_add_mod KX KY; have hmod := Nat.mod_lt KX hKY
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Nat.mul_le_mul_left KY (show KX / KY + 1 ≤ a from hlt)
        have h2 : KY * (KX / KY + 1) = KY * (KX / KY) + KY := by ring
        omega
      · have h1 := Nat.mul_le_mul_left KY (show a + 1 ≤ KX / KY from hgt)
        omega
    intro i; rw [hdiv]; have := ha_le i; have := hle_a1 i; omega
private lemma sum_eq_of_isBalancedCounts {KY KX : ℕ} {c : Fin KY → ℕ}
    (hc : ∑ i : Fin KY, c i = KX) (hbal : isBalancedCounts KY KX c) (g : ℕ → ℝ) :
    ∑ i : Fin KY, g (c i) =
      ((KX % KY : ℕ) : ℝ) * g (KX / KY + 1) + ((KY - KX % KY : ℕ) : ℝ) * g (KX / KY) := by
  set S₁ := Finset.univ.filter fun i : Fin KY ↦ c i = KX / KY + 1
  set S₀ := Finset.univ.filter fun i : Fin KY ↦ c i = KX / KY
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by omega
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact (hbal i).symm
  have hcards : S₁.card + S₀.card = KY := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hsum_c : S₁.card * (KX / KY + 1) + S₀.card * (KX / KY) = KX := by
    have hsplit : ∑ i : Fin KY, c i = S₁.card * (KX / KY + 1) + S₀.card * (KX / KY) := by
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]
      simp only [Finset.sum_const, smul_eq_mul]; rfl
    exact hsplit.symm.trans hc
  have hcard1 : S₁.card = KX % KY := by
    have hdm := Nat.div_add_mod KX KY; have hlin : (S₁.card + S₀.card) * (KX / KY) + S₁.card =
        S₁.card * (KX / KY + 1) + S₀.card * (KX / KY) := by ring
    rw [hcards, hsum_c] at hlin; omega
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2,
    Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard1,
    show S₀.card = KY - KX % KY by omega]
private def modRowAssign (KY KX : ℕ) (hKY : 1 ≤ KY) : Fin KX → Fin KY :=
  fun j ↦ ⟨j.1 % KY, Nat.mod_lt _ hKY⟩
private lemma isBalancedCounts_modRowAssign {KY KX : ℕ} (hKY : 1 ≤ KY) :
    isBalancedCounts KY KX (fiberCard (modRowAssign KY KX hKY)) := by
  intro i; set S := Finset.univ.filter fun j : Fin KX ↦ modRowAssign KY KX hKY j = i
  have hmod (j : Fin KX) (hj : j ∈ S) : j.1 % KY = i.1 :=
    congrArg Fin.val (Finset.mem_filter.mp hj).2
  have hinj : Set.InjOn (fun j : Fin KX ↦ j.1 / KY) S := fun j₁ hj₁ j₂ hj₂ hdiv ↦ by
    dsimp only at hdiv; ext; have h1 := Nat.div_add_mod j₁.1 KY; have h2 := Nat.div_add_mod j₂.1 KY
    rw [hmod j₁ hj₁] at h1; rw [hmod j₂ hj₂, ← hdiv] at h2; omega
  have hle : S.card ≤ KX / KY + 1 := by
    have hsub : S.image (fun j : Fin KX ↦ j.1 / KY) ⊆ Finset.range (KX / KY + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩; rw [Finset.mem_range]
      have hdm1 := Nat.div_add_mod j.1 KY; have hm1 := Nat.mod_lt j.1 hKY
      have hdm2 := Nat.div_add_mod KX KY; have hm2 := Nat.mod_lt KX hKY; have hjlt := j.2
      by_contra hge; have h1 := Nat.mul_le_mul_left KY (Nat.not_lt.mp hge)
      have h2 : KY * (KX / KY + 1) = KY * (KX / KY) + KY := by ring
      omega
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))
  have hge : KX / KY ≤ S.card := by
    have hlt_KX (k : Fin (KX / KY)) : i.1 + k.1 * KY < KX := by
      have hdm := Nat.div_add_mod KX KY; have hi := i.2
      have h1 := Nat.mul_le_mul_right KY (show k.1 + 1 ≤ KX / KY from k.2)
      have h2 : (k.1 + 1) * KY = KY + k.1 * KY := by ring
      have h3 : (KX / KY) * KY = KY * (KX / KY) := mul_comm _ _; omega
    let emb : Fin (KX / KY) ↪ Fin KX := ⟨fun k ↦ ⟨i.1 + k.1 * KY, hlt_KX k⟩, fun k₁ k₂ heq ↦ by
        ext; exact Nat.eq_of_mul_eq_mul_right hKY (Nat.add_left_cancel (congrArg Fin.val heq))⟩
    have himg : Finset.univ.map emb ⊆ S := fun j hj ↦ by
      rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, modRowAssign, Fin.ext_iff]
      change (i.1 + k.1 * KY) % KY = i.1; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    simpa using Finset.card_le_card himg
  change S.card = KX / KY ∨ S.card = KX / KY + 1; omega
/-- For `1 ≤ KY`, `IsBalancedBinaryColStochastic` is always inhabited on `Fin KY × Fin KX`. -/
theorem exists_isBalancedBinaryColStochastic {KY KX : ℕ} (hKY : 1 ≤ KY) :
    ∃ Λ : Matrix (Fin KY) (Fin KX) ℝ, IsBalancedBinaryColStochastic Λ :=
  ⟨binaryColMatrix (modRowAssign KY KX hKY),
    (binaryColMatrix_balanced_iff _).mpr (isBalancedCounts_modRowAssign hKY)⟩
private lemma discrete_smoothing_extremal {KY KX : ℕ} (hKY : 1 ≤ KY) :
    let c₀ := fiberCard (modRowAssign KY KX hKY)
    ∀ c : Fin KY → ℕ, ∑ i : Fin KY, c i = KX →
      (∑ i : Fin KY, Real.sqrt (c i) ≤ ∑ i : Fin KY, Real.sqrt (c₀ i)) ∧
      (∑ i : Fin KY, Real.sqrt (c i) = ∑ i : Fin KY, Real.sqrt (c₀ i) ↔ isBalancedCounts KY KX c) ∧
      (∑ i : Fin KY, (c₀ i : ℝ) ^ 2 ≤ ∑ i : Fin KY, (c i : ℝ) ^ 2) ∧
      (∑ i : Fin KY, (c i : ℝ) ^ 2 = ∑ i : Fin KY, (c₀ i : ℝ) ^ 2 ↔ isBalancedCounts KY KX c) := by
  intro c₀
  let P (c : Fin KY → ℕ) : Prop :=
    (∑ i : Fin KY, Real.sqrt (c i) ≤ ∑ i : Fin KY, Real.sqrt (c₀ i)) ∧
    (∑ i : Fin KY, Real.sqrt (c i) = ∑ i : Fin KY, Real.sqrt (c₀ i) ↔ isBalancedCounts KY KX c) ∧
    (∑ i : Fin KY, (c₀ i : ℝ) ^ 2 ≤ ∑ i : Fin KY, (c i : ℝ) ^ 2) ∧
    (∑ i : Fin KY, (c i : ℝ) ^ 2 = ∑ i : Fin KY, (c₀ i : ℝ) ^ 2 ↔ isBalancedCounts KY KX c)
  have hc₀_sum : ∑ i : Fin KY, c₀ i = KX := sum_fiberCard _
  have hc₀_bal : isBalancedCounts KY KX c₀ := isBalancedCounts_modRowAssign hKY
  suffices ∀ E : ℕ, ∀ c : Fin KY → ℕ, ∑ i : Fin KY, c i ^ 2 = E → ∑ i : Fin KY, c i = KX → P c from
    fun c hc ↦ this _ c rfl hc
  intro E; induction E using Nat.strongRecOn with
  | ind E ih =>
    intro c hE hc; by_cases hbal : isBalancedCounts KY KX c
    · have hsqrt := (sum_eq_of_isBalancedCounts hc hbal fun n ↦ Real.sqrt n).trans
        (sum_eq_of_isBalancedCounts hc₀_sum hc₀_bal fun n ↦ Real.sqrt n).symm
      have hsq := (sum_eq_of_isBalancedCounts hc hbal fun n ↦ (n : ℝ) ^ 2).trans
        (sum_eq_of_isBalancedCounts hc₀_sum hc₀_bal fun n ↦ (n : ℝ) ^ 2).symm
      exact ⟨hsqrt.le, ⟨fun _ ↦ hbal, fun _ ↦ hsqrt⟩, hsq.ge, ⟨fun _ ↦ hbal, fun _ ↦ hsq⟩⟩
    · have hnot_gap := mt (isBalancedCounts_iff_gap hKY hc).mpr hbal
      push Not at hnot_gap; obtain ⟨i₁, i₂, hgap⟩ := hnot_gap
      have hi_ne : i₁ ≠ i₂ := fun h ↦ by subst h; omega
      let c' : Fin KY → ℕ := fun i ↦ if i = i₁ then c i₁ + 1 else if i = i₂ then c i₂ - 1 else c i
      have hpair_add {M : Type} [AddCommMonoid M] (g : ℕ → M) :
          (∑ i : Fin KY, g (c' i)) =
            g (c i₁ + 1) + g (c i₂ - 1) + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g (c i) ∧
          (∑ i : Fin KY, g (c i)) =
            g (c i₁) + g (c i₂) + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g (c i) := by
        have hmem2 : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩
        have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g (c' i) =
            ∑ i ∈ (Finset.univ.erase i₁).erase i₂, g (c i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
              (Finset.mem_erase.mp hi).1]
        exact ⟨by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ hmem2, hrest]; simp [c', hi_ne.symm, add_assoc],
          by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ hmem2]; simp [add_assoc]⟩
      have hc'_sum : ∑ i : Fin KY, c' i = KX := by
        obtain ⟨h1, h2⟩ := hpair_add (fun n : ℕ ↦ n); omega
      have hE' : ∑ i : Fin KY, c' i ^ 2 < E := by
        obtain ⟨h1, h2⟩ := hpair_add (fun n : ℕ ↦ n ^ 2)
        obtain ⟨d, hd⟩ : ∃ d, c i₂ = c i₁ + 2 + d := ⟨c i₂ - (c i₁ + 2), by omega⟩
        have hlt_pair : (c i₁ + 1) ^ 2 + (c i₂ - 1) ^ 2 < c i₁ ^ 2 + c i₂ ^ 2 := by
          rw [hd, show c i₁ + 2 + d - 1 = c i₁ + 1 + d by omega]; nlinarith
        omega
      obtain ⟨ih_sqrt_le, _, ih_sq_ge, _⟩ := ih _ hE' c' rfl hc'_sum
      have hc2_ge : 1 ≤ c i₂ := by omega
      have hb1 : ((c i₂ - 1 : ℕ) : ℝ) = (c i₂ : ℝ) - 1 := by simp [Nat.cast_sub hc2_ge]
      have hba : (c i₁ : ℝ) + 2 ≤ (c i₂ : ℝ) := by exact_mod_cast (show c i₁ + 2 ≤ c i₂ by omega)
      have hsqrt_lt : ∑ i : Fin KY, Real.sqrt (c i) < ∑ i : Fin KY, Real.sqrt (c' i) := by
        obtain ⟨h1, h2⟩ := hpair_add (fun n ↦ Real.sqrt (n : ℝ))
        suffices Real.sqrt (c i₁ : ℝ) + Real.sqrt (c i₂ : ℝ) <
            Real.sqrt ((c i₁ + 1 : ℕ) : ℝ) + Real.sqrt ((c i₂ - 1 : ℕ) : ℝ) by linarith
        set a : ℝ := (c i₁ : ℝ); set b : ℝ := (c i₂ : ℝ); have ha : 0 ≤ a := Nat.cast_nonneg _
        rw [Nat.cast_add, Nat.cast_one, hb1]; have hsq_lt : (Real.sqrt a + Real.sqrt b) ^ 2 <
            (Real.sqrt (a + 1) + Real.sqrt (b - 1)) ^ 2 := by
          rw [add_sq, add_sq, Real.sq_sqrt ha, Real.sq_sqrt (by linarith),
            Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), mul_assoc 2, mul_assoc 2,
            ← Real.sqrt_mul ha, ← Real.sqrt_mul (by linarith)]
          linarith [Real.sqrt_lt_sqrt (by positivity) (show a * b < (a + 1) * (b - 1) by nlinarith)]
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (a + 1),
          Real.sqrt_nonneg (b - 1)]
      have hsq_gt : ∑ i : Fin KY, (c' i : ℝ) ^ 2 < ∑ i : Fin KY, (c i : ℝ) ^ 2 := by
        obtain ⟨h1, h2⟩ := hpair_add (fun n ↦ (n : ℝ) ^ 2)
        rw [Nat.cast_add, Nat.cast_one, hb1] at h1; nlinarith
      exact ⟨(hsqrt_lt.trans_le ih_sqrt_le).le,
        ⟨fun heq ↦ absurd heq (hsqrt_lt.trans_le ih_sqrt_le).ne, fun hb ↦ absurd hb hbal⟩,
        (ih_sq_ge.trans_lt hsq_gt).le,
        ⟨fun heq ↦ absurd heq (ih_sq_ge.trans_lt hsq_gt).ne', fun hb ↦ absurd hb hbal⟩⟩
open scoped Matrix.Norms.L2Operator in
private lemma subdiff_binaryColMatrix_eq_of_pos {KY KX : ℕ} {f : Fin KX → Fin KY}
    (hpos : ∀ i : Fin KY, 0 < fiberCard f i) {G : Matrix (Fin KY) (Fin KX) ℝ}
    (hG : G ∈ nuclearNormSubdiff (binaryColMatrix f)) :
    ∀ i j, G i j = (Real.sqrt (fiberCard f i))⁻¹ * binaryColMatrix f i j := by
  let U : Matrix (Fin KY) (Fin KY) ℝ := 1
  let V : Matrix (Fin KX) (Fin KY) ℝ :=
    Matrix.of fun j i ↦ (Real.sqrt (fiberCard f i))⁻¹ * binaryColMatrix f i j
  let σ : Fin KY → ℝ := fun i ↦ Real.sqrt (fiberCard f i); have hU : Uᵀ * U = 1 := by simp [U]
  have hσ : ∀ i : Fin KY, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos i))
  have hV : Vᵀ * V = 1 := normalizedBinaryCols_orthonormal f (Function.Embedding.refl _) hpos
  have hsvd : binaryColMatrix f = U * Matrix.diagonal σ * Vᵀ := by
    ext i j; have hrt_ne : Real.sqrt (fiberCard f i) ≠ 0 := (hσ i).ne'
    simp only [U, Matrix.one_mul, Matrix.mul_apply, Matrix.transpose_apply, V, σ, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]; field_simp [hrt_ne]
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  obtain ⟨W, hGW, hWit⟩ := (mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hsvd).mp hG
  have hW0 : W = 0 := by simpa [U] using ((isNuclearSubgradWitness_iff U V W).mp hWit).1
  intro i j; rw [hGW, hW0, add_zero]; simp [U, V, Matrix.one_mul]
/-- **Complete resolution of the `KY < KX` Schatten-1 maximizer conjecture**: for `1 ≤ KY`,
`KY < KX`, and `Λ ∈ colStochasticSet (Fin KY) (Fin KX)`, `IsMaxOn nuclearNorm` holds iff
`IsBalancedBinaryColStochastic Λ`. -/
theorem isMaxOn_nuclearNorm_colStochasticSet_iff_balanced {KY KX : ℕ}
    (hKY : 1 ≤ KY) (hlt : KY < KX) {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    IsMaxOn nuclearNorm (colStochasticSet (Fin KY) (Fin KX)) Λ ↔
      IsBalancedBinaryColStochastic Λ := by
  let f₀ := modRowAssign KY KX hKY; set S_max := nuclearNorm (binaryColMatrix f₀)
  have hBf_le (f : Fin KX → Fin KY) :
      nuclearNorm (binaryColMatrix f) ≤ S_max ∧
        (nuclearNorm (binaryColMatrix f) = S_max ↔ isBalancedCounts KY KX (fiberCard f)) := by
    obtain ⟨h1, h2, _, _⟩ := discrete_smoothing_extremal hKY (fiberCard f) (sum_fiberCard f)
    rw [nuclearNorm_binaryColMatrix f, show S_max = _ from nuclearNorm_binaryColMatrix f₀]
    exact ⟨h1, h2⟩
  have hupper (A : Matrix (Fin KY) (Fin KX) ℝ) (hA : A ∈ colStochasticSet (Fin KY) (Fin KX)) :
      nuclearNorm A ≤ S_max := by
    calc nuclearNorm A
        = nuclearNorm (∑ f : Fin KX → Fin KY, prodWeight A f • binaryColMatrix f) :=
          congrArg nuclearNorm (eq_sum_prodWeight_binaryColMatrix hA)
      _ ≤ ∑ f : Fin KX → Fin KY, prodWeight A f * nuclearNorm (binaryColMatrix f) :=
          (nuclearNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun f _ ↦ by
            rw [nuclearNorm_smul, abs_of_nonneg (prodWeight_nonneg hA f)])
      _ ≤ ∑ f : Fin KX → Fin KY, prodWeight A f * S_max := Finset.sum_le_sum fun f _ ↦
            mul_le_mul_of_nonneg_left (hBf_le f).1 (prodWeight_nonneg hA f)
      _ = S_max := by rw [← Finset.sum_mul, sum_prodWeight hA, one_mul]
  constructor
  · intro hmax
    have hΛ_eq_max := le_antisymm (hupper Λ hΛ) (hmax (binaryColMatrix_mem_colStochasticSet f₀))
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨G, hG_norm, hG_tr⟩ := exists_polar_factor_trace_eq Λ
    have htr_sum : ∑ f : Fin KX → Fin KY, prodWeight Λ f * (Gᵀ * binaryColMatrix f).trace =
        S_max := by
      rw [← hΛ_eq_max, ← hG_tr]; conv_rhs => rw [eq_sum_prodWeight_binaryColMatrix hΛ]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]).symm
    have htr_le (f : Fin KX → Fin KY) :
        (Gᵀ * binaryColMatrix f).trace ≤ nuclearNorm (binaryColMatrix f) :=
      (le_abs_self _).trans
        ((abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G (binaryColMatrix f)).trans
          (mul_le_of_le_one_left (nuclearNorm_nonneg _) hG_norm))
    have hf_tight (f : Fin KX → Fin KY) (hpos : 0 < prodWeight Λ f) :
        isBalancedCounts KY KX (fiberCard f) ∧ G ∈ nuclearNormSubdiff (binaryColMatrix f) := by
      have heq_tr := eq_of_prodWeight_sum_eq_bound hΛ
        (fun g ↦ (htr_le g).trans (hBf_le g).1) htr_sum hpos
      have heq_nn := le_antisymm (hBf_le f).1 (heq_tr ▸ htr_le f)
      exact ⟨(hBf_le f).2.mp heq_nn, mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mpr
        ⟨hG_norm, heq_tr.trans heq_nn.symm⟩⟩
    have hf_pos_card (f : Fin KX → Fin KY) (hbal : isBalancedCounts KY KX (fiberCard f))
        (i : Fin KY) : 0 < fiberCard f i := by
      have hq : 1 ≤ KX / KY := Nat.div_pos hlt.le hKY; rcases hbal i with h0 | h1 <;> omega
    obtain ⟨f₁, hf₁_pos⟩ := exists_pos_prodWeight hΛ; obtain ⟨hbal₁, hsub₁⟩ := hf_tight f₁ hf₁_pos
    have hG₁ := subdiff_binaryColMatrix_eq_of_pos (hf_pos_card f₁ hbal₁) hsub₁
    have huniq (f : Fin KX → Fin KY) (hf_pos : 0 < prodWeight Λ f) : f = f₁ := by
      obtain ⟨hbalf, hsubf⟩ := hf_tight f hf_pos
      have hGf := subdiff_binaryColMatrix_eq_of_pos (hf_pos_card f hbalf) hsubf; funext j
      have hpos_j : 0 < G (f j) j := by
        rw [hGf (f j) j]
        have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hf_pos_card f hbalf (f j)))
        simp [binaryColMatrix, hp]
      rw [hG₁ (f j) j] at hpos_j; by_contra hne; simp [binaryColMatrix, hne] at hpos_j
    rw [eq_binaryColMatrix_of_unique_pos_weight hΛ f₁ huniq]
    exact (binaryColMatrix_balanced_iff f₁).mpr hbal₁
  · intro hbal; obtain ⟨f, rfl⟩ := exists_unique_row_of_zeroOne_colStochastic hbal.1 hbal.2.1
    have hnn_eq := (hBf_le f).2.mpr ((binaryColMatrix_balanced_iff f).mp hbal)
    exact fun A hA ↦ hnn_eq.symm ▸ hupper A hA
/-- **Complete resolution of the `KY < KX` average-row-variance maximizer conjecture**: for
`1 ≤ KY`, `KY < KX`, and `Λ ∈ colStochasticSet (Fin KY) (Fin KX)`, `IsMaxOn avgRowVariance` holds
iff `IsBalancedBinaryColStochastic Λ`. -/
theorem isMaxOn_avgRowVariance_colStochasticSet_iff_balanced {KY KX : ℕ}
    (hKY : 1 ≤ KY) (hlt : KY < KX) {Λ : Matrix (Fin KY) (Fin KX) ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    IsMaxOn avgRowVariance (colStochasticSet (Fin KY) (Fin KX)) Λ ↔
      IsBalancedBinaryColStochastic Λ := by
  have hKX1 : 1 < KX := by omega
  have hKY_pos : (0 : ℝ) < (KY : ℝ) := Nat.cast_pos.mpr hKY
  have hKX_pos : (0 : ℝ) < (KX : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) < (KX : ℝ) := by exact_mod_cast hKX1
  have hc_pos : 0 < ((KX : ℝ) - 1) * (KY : ℝ) := mul_pos (by linarith) hKY_pos
  let f₀ := modRowAssign KY KX hKY; set V_max := avgRowVariance (binaryColMatrix f₀)
  have hBf_le (f : Fin KX → Fin KY) :
      avgRowVariance (binaryColMatrix f) ≤ V_max ∧
        (avgRowVariance (binaryColMatrix f) = V_max ↔ isBalancedCounts KY KX (fiberCard f)) := by
    obtain ⟨_, _, hsq_ge, hsq_iff⟩ :=
      discrete_smoothing_extremal hKY (fiberCard f) (sum_fiberCard f)
    have hm1 := mul_avgRowVariance_binaryColMatrix hKY hKX1 f
    have hm0 := mul_avgRowVariance_binaryColMatrix hKY hKX1 f₀
    have hmul_le : ((KX : ℝ) - 1) * (KY : ℝ) * avgRowVariance (binaryColMatrix f) ≤
        ((KX : ℝ) - 1) * (KY : ℝ) * V_max := by
      rw [hm1, hm0]; linarith [mul_le_mul_of_nonneg_left hsq_ge (inv_nonneg.mpr hKX_pos.le)]
    rw [← hsq_iff]
    refine ⟨le_of_mul_le_mul_left hmul_le hc_pos, fun heq ↦ ?_,
      fun hsq_eq ↦ mul_left_cancel₀ hc_pos.ne' (by rw [hm1, hm0, hsq_eq])⟩
    have hmeq : ((KX : ℝ) - 1) * (KY : ℝ) * avgRowVariance (binaryColMatrix f) =
        ((KX : ℝ) - 1) * (KY : ℝ) * V_max := by rw [heq]
    rw [hm1, hm0] at hmeq
    have := congrArg ((KX : ℝ) * ·) (show (KX : ℝ)⁻¹ * ∑ i : Fin KY, (fiberCard f i : ℝ) ^ 2 =
      (KX : ℝ)⁻¹ * ∑ i : Fin KY, (fiberCard f₀ i : ℝ) ^ 2 by linarith)
    simpa only [mul_inv_cancel_left₀ hKX_pos.ne'] using this
  have hV_nondeg : KY = 1 ∨ 0 < V_max := by
    rcases eq_or_lt_of_le hKY with rfl | hKY2
    · exact Or.inl rfl
    · refine Or.inr (lt_of_le_of_ne (avgRowVariance_nonneg _ hKX1) fun h0 ↦ ?_)
      have hrow0 := congrFun ((avgRowVariance_eq_zero_iff_col_eq hKY (by omega)).mp h0.symm
        ⟨0, by omega⟩ ⟨1, by omega⟩) ⟨0, by omega⟩
      have hf00 : f₀ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [f₀, modRowAssign]
      have hf01 : f₀ ⟨1, by omega⟩ = ⟨1, hKY2⟩ := by
        ext; simp [f₀, modRowAssign, Nat.mod_eq_of_lt hKY2]
      simp [Matrix.col_apply, binaryColMatrix, hf00, hf01, Fin.ext_iff] at hrow0
  constructor
  · intro hmax
    have hΛ_eq_max := le_antisymm (avgRowVariance_le_and_eq_binary_of_mem_colStochasticSet hKY hKX1
      hΛ fun f ↦ (hBf_le f).1).1 (hmax (binaryColMatrix_mem_colStochasticSet f₀))
    obtain ⟨f₁, rfl, hf₁_eq⟩ := (avgRowVariance_le_and_eq_binary_of_mem_colStochasticSet hKY hKX1
      hΛ fun f ↦ (hBf_le f).1).2 hV_nondeg hΛ_eq_max
    exact (binaryColMatrix_balanced_iff f₁).mpr ((hBf_le f₁).2.mp hf₁_eq)
  · intro hbal; obtain ⟨f, rfl⟩ := exists_unique_row_of_zeroOne_colStochastic hbal.1 hbal.2.1
    have hv_eq := (hBf_le f).2.mpr ((binaryColMatrix_balanced_iff f).mp hbal)
    exact fun A hA ↦ hv_eq.symm ▸
      (avgRowVariance_le_and_eq_binary_of_mem_colStochasticSet hKY hKX1 hA fun g ↦ (hBf_le g).1).1
private lemma div_eq_one_of_lt_two_mul {KY KX : ℕ} (hKY : 1 ≤ KY) (hlt : KY < KX)
    (hlt2 : KX < 2 * KY) : KX / KY = 1 := by
  have hq_pos : 1 ≤ KX / KY := Nat.div_pos hlt.le hKY
  have hdm := Nat.div_add_mod KX KY; by_contra hne
  have h1 := Nat.mul_le_mul_left KY (show 2 ≤ KX / KY by omega)
  have h2' : KY * 2 = 2 * KY := mul_comm KY 2; omega
/-- **Equivalence with the conjectured permutation-column split in the `KX ≤ 2 * KY` regime**:
when `1 ≤ KY`, `KY < KX`, and `KX ≤ 2 * KY`, `IsBalancedBinaryColStochastic Λ` holds iff up to a
column permutation `σ : Equiv.Perm (Fin KX)`, the first `KY` columns form a `KY × KY` permutation
matrix and the remaining `KX - KY` columns have entries `if i = e j then 1 else 0` for an injection
`e : Fin (KX - KY) ↪ Fin KY`. -/
theorem isBalancedBinaryColStochastic_iff_exists_perm_split {KY KX : ℕ}
    (hKY : 1 ≤ KY) (hlt : KY < KX) (hle : KX ≤ 2 * KY) (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    IsBalancedBinaryColStochastic Λ ↔ ∃ (σ : Equiv.Perm (Fin KX)) (e : Fin (KX - KY) ↪ Fin KY),
        IsPermMatrix (Λ.submatrix id (σ ∘ Fin.castLE hlt.le)) ∧
        ∀ (i : Fin KY) (j : Fin (KX - KY)),
          Λ i (σ ⟨KY + j.1, by omega⟩) = if i = e j then 1 else 0 := by
  classical
  constructor
  · intro hbal; obtain ⟨f, rfl⟩ := exists_unique_row_of_zeroOne_colStochastic hbal.1 hbal.2.1
    have hc_bal := (binaryColMatrix_balanced_iff f).mp hbal
    have hc_12 (i : Fin KY) : fiberCard f i = 1 ∨ fiberCard f i = 2 := by
      rcases lt_or_eq_of_le hle with hlt2 | heq2
      · simpa [div_eq_one_of_lt_two_mul hKY hlt hlt2] using hc_bal i
      · have hq2 : KX / KY = 2 := by rw [heq2, Nat.mul_div_cancel 2 hKY]
        have hge2 (k : Fin KY) : 2 ≤ fiberCard f k := by have := hc_bal k; rw [hq2] at this; omega
        have hsum_eq : ∑ k : Fin KY, fiberCard f k = ∑ _ : Fin KY, 2 := by
          rw [sum_fiberCard f, heq2, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
        exact Or.inr ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hge2 k).mp hsum_eq.symm i
          (Finset.mem_univ i)).symm
    have hex_col (i : Fin KY) : ∃ j : Fin KX, f j = i := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < fiberCard f i by
        rcases hc_12 i with h1 | h2 <;> omega)
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    choose g hg using hex_col
    have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ by rw [← hg i₁, ← hg i₂, h]
    let S₁ : Finset (Fin KX) := Finset.univ.image g; let S₂ : Finset (Fin KX) := S₁ᶜ
    have hS₂_card : Fintype.card S₂ = Fintype.card (Fin (KX - KY)) := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin,
        Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    let φ : Fin (KX - KY) ≃ S₂ := (Fintype.equivOfCardEq hS₂_card).symm
    have he_inj : Function.Injective (fun j : Fin (KX - KY) ↦ f (φ j).1) := fun j₁ j₂ hfeq ↦ by
      set i := f (φ j₁).1
      let F := Finset.univ.filter fun col : Fin KX ↦ f col = i; let E := F.erase (g i)
      have hcard_le1 : E.card ≤ 1 := by
        have hgi : g i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg i⟩
        rw [show E = F.erase (g i) from rfl, Finset.card_erase_of_mem hgi]
        change fiberCard f i - 1 ≤ 1; rcases hc_12 i with h1 | h2 <;> omega
      have hmem1 : (φ j₁).1 ∈ E := Finset.mem_erase.mpr ⟨fun hv ↦
        (Finset.mem_compl.mp (φ j₁).2) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hv.symm⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hmem2 : (φ j₂).1 ∈ E := Finset.mem_erase.mpr ⟨fun hv ↦
        (Finset.mem_compl.mp (φ j₂).2) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hv.symm⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq.symm⟩⟩
      exact φ.injective (Subtype.ext (Finset.card_le_one.mp hcard_le1 _ hmem1 _ hmem2))
    let σ_fun : Fin KX → Fin KX := fun k ↦
      if hk : k.1 < KY then g ⟨k.1, hk⟩ else (φ ⟨k.1 - KY, by omega⟩).1
    have hσ_inj : Function.Injective σ_fun := fun k₁ k₂ heq ↦ by
      by_cases h1 : k₁.1 < KY <;> by_cases h2 : k₂.1 < KY
      · simp only [σ_fun, dite_eq_left h1, dite_eq_left h2] at heq
        exact Fin.ext (Fin.mk.inj (hg_inj heq))
      · simp only [σ_fun, dite_eq_left h1, dite_eq_right h2] at heq
        exact ((Finset.mem_compl.mp (φ ⟨k₂.1 - KY, by omega⟩).2)
          (heq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))).elim
      · simp only [σ_fun, dite_eq_right h1, dite_eq_left h2] at heq
        exact ((Finset.mem_compl.mp (φ ⟨k₁.1 - KY, by omega⟩).2)
          (heq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))).elim
      · simp only [σ_fun, dite_eq_right h1, dite_eq_right h2] at heq
        have hj := Fin.mk.inj (φ.injective (Subtype.ext heq)); ext; omega
    let σ := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨σ, ⟨fun j ↦ f (φ j).1, he_inj⟩, isPermMatrix_iff_exists_perm.mpr ⟨1, ?_⟩, fun i j ↦ ?_⟩
    · ext i k; have hσk : σ (Fin.castLE hlt.le k) = g k := by
        change σ_fun (Fin.castLE hlt.le k) = g k; simp [σ_fun]
      simp [Matrix.submatrix_apply, hσk, binaryColMatrix, hg k]
    · have hσj : σ ⟨KY + j.1, by omega⟩ = (φ j).1 := by
        change σ_fun ⟨KY + j.1, by omega⟩ = (φ j).1; simp [σ_fun, show ¬ KY + j.1 < KY by omega]
      simp [hσj, binaryColMatrix]
  · rintro ⟨σ, e, hP, hrem⟩; obtain ⟨τ, hτ⟩ := isPermMatrix_iff_exists_perm.mp hP
    let f : Fin KX → Fin KY := fun col ↦
      if hk : (σ.symm col).1 < KY then τ.symm ⟨(σ.symm col).1, hk⟩
      else e ⟨(σ.symm col).1 - KY, by omega⟩
    have hΛ_eq : Λ = binaryColMatrix f := by
      ext i col; set k := σ.symm col; rw [(σ.apply_symm_apply col).symm]
      simp only [binaryColMatrix, Matrix.of_apply, f, σ.symm_apply_apply]; by_cases hk : k.1 < KY
      · rw [dite_eq_left hk]; let k' : Fin KY := ⟨k.1, hk⟩
        have h1 : Λ i (σ k) = (τ.permMatrix ℝ) i k' := by
          simpa only [Matrix.submatrix_apply, id_eq, Function.comp_apply,
            show Fin.castLE hlt.le k' = k from Fin.ext rfl] using congrFun (congrFun hτ i) k'
        rw [h1]; simp only [PEquiv.toMatrix_toPEquiv_apply]; by_cases h : k' = τ i
        · rw [h, Pi.single_eq_same, ite_eq_left ((τ.eq_symm_apply).mpr h.symm)]
        · rw [Pi.single_eq_of_ne h, ite_eq_right (fun heq ↦ h ((τ.eq_symm_apply).mp heq).symm)]
      · rw [dite_eq_right hk]; let j : Fin (KX - KY) := ⟨k.1 - KY, by omega⟩
        simpa only [show (⟨KY + j.1, by omega⟩ : Fin KX) = k by ext; simp [j]; omega] using hrem i j
    rw [hΛ_eq]
    refine ⟨binaryColMatrix_mem_zeroOneSet f, binaryColMatrix_mem_colStochasticSet f, fun i ↦ ?_⟩
    have hrow_perm : ∑ col : Fin KX, binaryColMatrix f i col =
        1 + ∑ j : Fin (KX - KY), if i = e j then (1 : ℝ) else 0 := by
      rw [(Equiv.sum_comp σ fun col ↦ binaryColMatrix f i col).symm,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin KX ↦ k.1 < KY)]
      have hleft : ∑ k ∈ Finset.univ.filter (fun k : Fin KX ↦ k.1 < KY),
          binaryColMatrix f i (σ k) = 1 := by
        have hmem : Fin.castLE hlt.le (τ i) ∈ Finset.univ.filter (fun k : Fin KX ↦ k.1 < KY) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (τ i).2⟩
        rw [Finset.sum_eq_single (Fin.castLE hlt.le (τ i)) (fun k hk hne ↦ ?_)
          (fun hm ↦ absurd hmem hm)]
        · simp [binaryColMatrix, f]
        · have hlt_k : k.1 < KY := (Finset.mem_filter.mp hk).2
          have hne' : i ≠ τ.symm ⟨k.1, hlt_k⟩ := fun heq ↦ hne (by
            have := (τ.eq_symm_apply).mp heq; ext; exact (congrArg Fin.val this).symm)
          simp [binaryColMatrix, f, dite_eq_left hlt_k, hne']
      have hright : ∑ k ∈ Finset.univ.filter (fun k : Fin KX ↦ ¬ k.1 < KY),
          binaryColMatrix f i (σ k) = ∑ j : Fin (KX - KY), if i = e j then (1 : ℝ) else 0 :=
        Finset.sum_bij (fun k hk ↦ ⟨k.1 - KY, by have := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
            have hv := congrArg Fin.val h; dsimp only at hv; ext; omega)
          (fun j _ ↦ ⟨⟨KY + j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
          (fun k hk ↦ by simp [binaryColMatrix, f, dite_eq_right (Finset.mem_filter.mp hk).2])
      rw [hleft, hright]
    rw [hrow_perm]; rcases lt_or_eq_of_le hle with hlt2 | heq2
    · rw [div_eq_one_of_lt_two_mul hKY hlt hlt2]
      by_cases hex : ∃ j : Fin (KX - KY), i = e j
      · rcases hex with ⟨j₀, rfl⟩; right
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [e.injective.ne hj.symm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; norm_num
      · left; push Not at hex; rw [Finset.sum_eq_zero fun j _ ↦ by simp [hex j]]; norm_num
    · have hq2 : KX / KY = 2 := by rw [heq2, Nat.mul_div_cancel 2 hKY]
      let eqv : Fin KY ≃ Fin (KX - KY) := finCongr (by omega)
      obtain ⟨k₀, hk₀⟩ := (Finite.injective_iff_bijective.mp (e.injective.comp eqv.injective)).2 i
      left; rw [hq2, Finset.sum_eq_single (eqv k₀) (fun j _ hj ↦ by
          simp [show i ≠ e j from hk₀ ▸ e.injective.ne hj.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [hk₀.symm]; norm_num
/-- In `1 ≤ KY < KX ≤ 2 * KY`, `Λ ∈ colStochasticSet` maximizes `nuclearNorm` iff split holds. -/
theorem isMaxOn_nuclearNorm_iff_exists_perm_split {KY KX : ℕ}
    (hKY : 1 ≤ KY) (hlt : KY < KX) (hle : KX ≤ 2 * KY)
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    IsMaxOn nuclearNorm (colStochasticSet (Fin KY) (Fin KX)) Λ ↔
      ∃ (σ : Equiv.Perm (Fin KX)) (e : Fin (KX - KY) ↪ Fin KY),
        IsPermMatrix (Λ.submatrix id (σ ∘ Fin.castLE hlt.le)) ∧
        ∀ i (j : Fin (KX - KY)), Λ i (σ ⟨KY + j.1, by omega⟩) = if i = e j then 1 else 0 :=
  (isMaxOn_nuclearNorm_colStochasticSet_iff_balanced hKY hlt hΛ).trans
    (isBalancedBinaryColStochastic_iff_exists_perm_split hKY hlt hle Λ)
/-- In `1 ≤ KY < KX ≤ 2 * KY`, `Λ ∈ colStochasticSet` maximizes `avgRowVariance` iff split holds. -/
theorem isMaxOn_avgRowVariance_iff_exists_perm_split {KY KX : ℕ}
    (hKY : 1 ≤ KY) (hlt : KY < KX) (hle : KX ≤ 2 * KY)
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) :
    IsMaxOn avgRowVariance (colStochasticSet (Fin KY) (Fin KX)) Λ ↔
      ∃ (σ : Equiv.Perm (Fin KX)) (e : Fin (KX - KY) ↪ Fin KY),
        IsPermMatrix (Λ.submatrix id (σ ∘ Fin.castLE hlt.le)) ∧
        ∀ i (j : Fin (KX - KY)), Λ i (σ ⟨KY + j.1, by omega⟩) = if i = e j then 1 else 0 :=
  (isMaxOn_avgRowVariance_colStochasticSet_iff_balanced hKY hlt hΛ).trans
    (isBalancedBinaryColStochastic_iff_exists_perm_split hKY hlt hle Λ)
/-- On `Fin 2 × Fin 5` (`5 > 2 * 2`), no injection `Fin (5 - 2) ↪ Fin 2` exists, while
`IsBalancedBinaryColStochastic` is nonempty and characterizes maximizers of both measures. -/
theorem fin2_fin5_balanced_not_perm_split :
    ¬ Nonempty (Fin (5 - 2) ↪ Fin 2) ∧ ∃ Λ : Matrix (Fin 2) (Fin 5) ℝ,
        IsBalancedBinaryColStochastic Λ ∧
        IsMaxOn nuclearNorm (colStochasticSet (Fin 2) (Fin 5)) Λ ∧
        IsMaxOn avgRowVariance (colStochasticSet (Fin 2) (Fin 5)) Λ := by
  refine ⟨fun ⟨e⟩ ↦ by have hcard := Fintype.card_le_of_embedding e; simp at hcard, ?_⟩
  obtain ⟨Λ, hbal⟩ := exists_isBalancedBinaryColStochastic (KX := 5) (by omega : 1 ≤ 2)
  exact ⟨Λ, hbal,
    (isMaxOn_nuclearNorm_colStochasticSet_iff_balanced (by omega) (by omega) hbal.2.1).mpr hbal,
    (isMaxOn_avgRowVariance_colStochasticSet_iff_balanced (by omega) (by omega) hbal.2.1).mpr hbal⟩
end BalancedConjectureResolution
end Papers.arxiv_2203_05993
