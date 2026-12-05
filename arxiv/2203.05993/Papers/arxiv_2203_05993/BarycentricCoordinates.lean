module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Niklas Wulkow, "Measuring dependencies between
variables of a dynamical system using fuzzy affiliations", arXiv:2203.05993v1,
https://arxiv.org/abs/2203.05993v1. Original paper copyright (c) 2022 Niklas Wulkow, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic

/-!
# Scalable Probabilistic Approximation and Barycentric Coordinates

This module formalizes Section 2 of Niklas Wulkow, *Measuring dependencies between variables of a
dynamical system using fuzzy affiliations* (`arXiv:2203.05993v1`), covering:

1. **Simplex and column-stochastic compactness and action properties**: closedness and compactness
   of `TauCeti.probVecSet` and `Matrix.colStochasticSet`, invariance of probability vectors under
   column-stochastic matrices, the weighted-column-average expansion of matrix-vector products, and
   the convex-hull characterization of exact barycentric representability.
2. **SPA I optimization, lossless representation, and non-uniqueness**: the Frobenius reconstruction
   objective `Matrix.spaOneLoss`, joint (`Matrix.IsSPAOneMinimizer`) and fixed-landmark
   (`Matrix.IsFixedLandmarkSPAMinimizer`) optimality predicates, existence of fixed-landmark
   minimizers, lossless affine-simplex representation for `D < K` with arbitrary trailing landmark
   columns (`Matrix.exists_lossless_spaOne_of_gt_dim`), and non-uniqueness of SPA I minimizers for
   `1 ≤ D` and `1 < K` (`Matrix.exists_ne_isSPAOneMinimizer_of_one_lt`).
3. **Reference-coordinate barycentric projection**: the Euclidean best-approximation set
   `Matrix.barycentricBestApproxSet`, its nonemptiness, closedness, convexity, and exact-fiber
   collapse inside the landmark convex hull, together with existence and uniqueness of the minimal
   `L²`-step coordinate `Matrix.barycentricProj` via Hilbert space convex projection.
4. **Induced barycentric dynamics and SPA II transition estimation**: autonomous
   (`Matrix.barycentricStep`) and coupled (`Matrix.coupledBarycentricStep`) one-step barycentric
   maps, the SPA II Frobenius objective `Matrix.spaTwoLoss` and optimality predicate
   `Matrix.IsSPATwoMinimizer`, existence of optimal column-stochastic transition matrices,
   time-lagged trajectory window matrices (`Matrix.lagSourceMatrix`, `Matrix.lagTargetMatrix`), and
   the unit-square `D = 2, K = 4` barycentric witness (`Matrix.squareLandmarks`).

## Main declarations

* `Matrix.isClosed_probVecSet`, `Matrix.isCompact_probVecSet`,
  `Matrix.isClosed_colStochasticSet`, `Matrix.isCompact_colStochasticSet`,
  `Matrix.mulVec_mem_probVecSet_of_mem_colStochasticSet`, `Matrix.mulVec_eq_sum_col_smul`,
  `Matrix.mem_convexHull_range_col_iff_exists_probVecSet`.
* `Matrix.spaOneLoss`, `Matrix.IsSPAOneMinimizer`, `Matrix.IsFixedLandmarkSPAMinimizer`,
  `Matrix.exists_isFixedLandmarkSPAMinimizer`, `Matrix.exists_lossless_spaOne_of_gt_dim`,
  `Matrix.exists_ne_isSPAOneMinimizer_of_one_lt`.
* `Matrix.barycentricBestApproxSet`, `Matrix.barycentricBestApproxSet_nonempty`,
  `Matrix.isClosed_barycentricBestApproxSet`, `Matrix.convex_barycentricBestApproxSet`,
  `Matrix.barycentricBestApproxSet_eq_fiber_of_mem_convexHull`,
  `Matrix.existsUnique_barycentricProj`, `Matrix.barycentricProj`.
* `Matrix.barycentricStep`, `Matrix.coupledBarycentricStep`, `Matrix.spaTwoLoss`,
  `Matrix.IsSPATwoMinimizer`, `Matrix.exists_isSPATwoMinimizer`, `Matrix.lagSourceMatrix`,
  `Matrix.lagTargetMatrix`.
* `Matrix.squareLandmarks`, `Matrix.squareCenter`,
  `Matrix.exists_ne_probVecSet_mulVec_squareLandmarks_eq_squareCenter`,
  `Matrix.barycentricProj_squareLandmarks_squareCenter`.

## Source correspondence

Read against `SPA.tex` (`\label{sec:method}`, lines 1–189):

* `\label{eq:SPA1}`: `Matrix.spaOneLoss`, `Matrix.IsSPAOneMinimizer`,
  `Matrix.IsFixedLandmarkSPAMinimizer`, `Matrix.exists_isFixedLandmarkSPAMinimizer`.
* `\label{eq:XSigmagamma}` and `\label{rem:SPA1notunique}`:
  `Matrix.mem_convexHull_range_col_iff_exists_probVecSet`,
  `Matrix.exists_lossless_spaOne_of_gt_dim`, `Matrix.exists_ne_isSPAOneMinimizer_of_one_lt`.
* `\label{fig:spabild}`: `Matrix.squareLandmarks`, `Matrix.squareCenter`,
  `Matrix.exists_ne_probVecSet_mulVec_squareLandmarks_eq_squareCenter`,
  `Matrix.barycentricProj_squareLandmarks_squareCenter`.
* `\label{eq:rhoK>D}`: `Matrix.barycentricBestApproxSet`,
  `Matrix.existsUnique_barycentricProj`, `Matrix.barycentricProj`,
  `Matrix.mulVec_barycentricProj_of_mem_convexHull`, `Matrix.barycentricProj_self_of_mulVec_eq`.
* `\label{eq:gammadynamics}`: `Matrix.barycentricStep`,
  `Matrix.barycentricProj_step_eq_barycentricStep`,
  `Matrix.mulVec_barycentricStep_of_mem_convexHull`.
* `\label{eq:SPA2}`, `\label{eq:SPA2dynamics}`, and `\label{eq:SPA2XtoY}`:
  `Matrix.spaTwoLoss`, `Matrix.IsSPATwoMinimizer`, `Matrix.exists_isSPATwoMinimizer`,
  `Matrix.lagSourceMatrix`, `Matrix.lagTargetMatrix`, `Matrix.spaTwoLoss_lag_eq_zero_iff`.
* `\label{eq:wYX}`: `Matrix.coupledBarycentricStep`,
  `Matrix.barycentricProj_coupled_eq_coupledBarycentricStep`,
  `Matrix.mulVec_coupledBarycentricStep_of_mem_convexHull`.
* `\label{eq:LambdaXYmapping}`: `Matrix.mulVec_mem_probVecSet_of_mem_colStochasticSet`,
  `Matrix.mulVec_eq_sum_col_smul`.

-/

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2203_05993

/-! ### 1. Simplex and column-stochastic compactness and action helpers -/

section SimplexAndStochastic

/-- The standard probability simplex `TauCeti.probVecSet K` is closed in `Fin K → ℝ`. -/
theorem isClosed_probVecSet {K : ℕ} : IsClosed (TauCeti.probVecSet K) := by
  have h_eq : TauCeti.probVecSet K =
      (⋂ i : Fin K, {v : Fin K → ℝ | 0 ≤ v i}) ∩ {v : Fin K → ℝ | ∑ i : Fin K, v i = 1} := by
    ext v
    simp only [TauCeti.mem_probVecSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- The standard probability simplex `TauCeti.probVecSet K` is compact in `Fin K → ℝ`. -/
theorem isCompact_probVecSet {K : ℕ} : IsCompact (TauCeti.probVecSet K) := by
  refine (isCompact_Icc (a := (0 : Fin K → ℝ)) (b := fun _ ↦ (1 : ℝ))).of_isClosed_subset
    isClosed_probVecSet ?_
  intro v hv
  rw [TauCeti.mem_probVecSet_iff] at hv
  refine ⟨fun i ↦ hv.1 i, fun i ↦ ?_⟩
  calc v i ≤ ∑ j : Fin K, v j := Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)
    _ = 1 := hv.2

/-- The set `Matrix.colStochasticSet (Fin K) m` of rectangular column-stochastic matrices is closed.
-/
theorem isClosed_colStochasticSet {K : ℕ} {m : Type*} :
    IsClosed (colStochasticSet (Fin K) m) := by
  have h_eq : colStochasticSet (Fin K) m =
      (⋂ (i : Fin K) (j : m), {A : Matrix (Fin K) m ℝ | 0 ≤ A i j}) ∩
        ⋂ j : m, {A : Matrix (Fin K) m ℝ | ∑ i : Fin K, A i j = 1} := by
    ext A
    simp only [mem_colStochasticSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_).inter (isClosed_iInter fun j ↦ ?_)
  · exact isClosed_le continuous_const (continuous_id.matrix_elem i j)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i j)
      continuous_const

/-- The set `Matrix.colStochasticSet (Fin K) m` of rectangular column-stochastic matrices is
compact. -/
theorem isCompact_colStochasticSet {K : ℕ} {m : Type*} :
    IsCompact (colStochasticSet (Fin K) m) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix).of_isClosed_subset
    isClosed_colStochasticSet ?_
  intro A hA i j
  rw [mem_colStochasticSet_iff] at hA
  refine ⟨hA.1 i j, ?_⟩
  calc A i j ≤ ∑ k : Fin K, A k j :=
        Finset.single_le_sum (fun k _ ↦ hA.1 k j) (Finset.mem_univ i)
    _ = 1 := hA.2 j

/-- Multiplying a probability vector in `TauCeti.probVecSet KX` by a column-stochastic matrix in
`Matrix.colStochasticSet (Fin KY) (Fin KX)` yields a probability vector in
`TauCeti.probVecSet KY`. -/
theorem mulVec_mem_probVecSet_of_mem_colStochasticSet {KY KX : ℕ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} {γ : Fin KX → ℝ}
    (hΛ : Λ ∈ colStochasticSet (Fin KY) (Fin KX)) (hγ : γ ∈ TauCeti.probVecSet KX) :
    Λ *ᵥ γ ∈ TauCeti.probVecSet KY := by
  rw [mem_colStochasticSet_iff] at hΛ
  rw [TauCeti.mem_probVecSet_iff] at hγ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΛ.1 i j) (hγ.1 j)
  · calc ∑ i : Fin KY, (Λ *ᵥ γ) i
        = ∑ i : Fin KY, ∑ j : Fin KX, Λ i j * γ j := by simp [mulVec, dotProduct]
      _ = ∑ j : Fin KX, (∑ i : Fin KY, Λ i j) * γ j := by
          rw [Finset.sum_comm]
          simp [Finset.sum_mul]
      _ = ∑ j : Fin KX, γ j := by simp [hΛ.2]
      _ = 1 := hγ.2

/-- Matrix-vector multiplication expands as the `γ`-weighted sum of the columns of `Λ`. -/
theorem mulVec_eq_sum_col_smul {KY KX : ℕ}
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) (γ : Fin KX → ℝ) :
    Λ *ᵥ γ = ∑ j : Fin KX, γ j • Λ.col j := by
  ext i
  simp [mulVec, dotProduct, mul_comm]

/-- A vector `x : Fin D → ℝ` lies in the convex hull of the columns of `L` if and only if `x`
admits exact barycentric coordinates `γ ∈ TauCeti.probVecSet K` with `L *ᵥ γ = x`. -/
theorem mem_convexHull_range_col_iff_exists_probVecSet {D K : ℕ}
    (L : Matrix (Fin D) (Fin K) ℝ) (x : Fin D → ℝ) :
    x ∈ convexHull ℝ (Set.range L.col) ↔ ∃ γ ∈ TauCeti.probVecSet K, L *ᵥ γ = x := by
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hw₀, hw₁, rfl⟩
    classical
    let γ : Fin K → ℝ := fun j ↦ if j ∈ s then w j else 0
    have hγ_sum : ∑ j : Fin K, γ j = 1 := by
      simpa [γ] using hw₁
    have hγ : γ ∈ TauCeti.probVecSet K := by
      rw [TauCeti.mem_probVecSet_iff]
      refine ⟨fun j ↦ ?_, hγ_sum⟩
      by_cases hj : j ∈ s
      · simp [γ, hj, hw₀ j hj]
      · simp [γ, hj]
    refine ⟨γ, hγ, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination s L.col w hw₁, mulVec_eq_sum_col_smul]
    simp [γ]
  · rintro ⟨γ, hγ, rfl⟩
    rw [TauCeti.mem_probVecSet_iff] at hγ
    refine ⟨Finset.univ, γ, fun j _ ↦ hγ.1 j, hγ.2, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ L.col γ hγ.2,
      mulVec_eq_sum_col_smul]

end SimplexAndStochastic

/-! ### 2. SPA I optimization, lossless representation, and non-uniqueness -/

open scoped Matrix.Norms.Frobenius

section SPAOne

private lemma continuous_mulVec_right {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) :
    Continuous fun γ : Fin K → ℝ ↦ L *ᵥ γ :=
  continuous_pi fun i ↦ by
    simpa [mulVec, dotProduct] using
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- The SPA I Frobenius reconstruction loss `‖X - L * Γ‖_F` of data matrix `X` with respect to
landmark matrix `L` and coordinate matrix `Γ`. -/
noncomputable def spaOneLoss {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ‖X - L * Γ‖

/-- Definitional expansion of `Matrix.spaOneLoss`. -/
theorem spaOneLoss_def {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) :
    spaOneLoss X L Γ = ‖X - L * Γ‖ :=
  rfl

/-- `Matrix.spaOneLoss` is nonnegative. -/
theorem spaOneLoss_nonneg {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) :
    0 ≤ spaOneLoss X L Γ :=
  norm_nonneg _

@[simp, grind =]
theorem spaOneLoss_eq_zero_iff {D K T : ℕ} {X : Matrix (Fin D) (Fin T) ℝ}
    {L : Matrix (Fin D) (Fin K) ℝ} {Γ : Matrix (Fin K) (Fin T) ℝ} :
    spaOneLoss X L Γ = 0 ↔ X = L * Γ := by
  rw [spaOneLoss_def, norm_eq_zero, sub_eq_zero]

/-- `(L, Γ)` is a global minimizer of the SPA I optimization problem for `X` if `Γ` is
column-stochastic and achieves the minimal Frobenius reconstruction loss among all landmark
matrices `L'` and column-stochastic coordinate matrices `Γ'`. -/
def IsSPAOneMinimizer {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) : Prop :=
  Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
    ∀ (L' : Matrix (Fin D) (Fin K) ℝ) (Γ' : Matrix (Fin K) (Fin T) ℝ),
      Γ' ∈ colStochasticSet (Fin K) (Fin T) → spaOneLoss X L Γ ≤ spaOneLoss X L' Γ'

/-- Definitional expansion of `Matrix.IsSPAOneMinimizer`. -/
theorem isSPAOneMinimizer_def {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) :
    IsSPAOneMinimizer X L Γ ↔
      Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
        ∀ (L' : Matrix (Fin D) (Fin K) ℝ) (Γ' : Matrix (Fin K) (Fin T) ℝ),
          Γ' ∈ colStochasticSet (Fin K) (Fin T) → spaOneLoss X L Γ ≤ spaOneLoss X L' Γ' := by
  rw [IsSPAOneMinimizer]

@[simp, grind =]
theorem isSPAOneMinimizer_iff {D K T : ℕ} {X : Matrix (Fin D) (Fin T) ℝ}
    {L : Matrix (Fin D) (Fin K) ℝ} {Γ : Matrix (Fin K) (Fin T) ℝ} :
    IsSPAOneMinimizer X L Γ ↔
      Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
        ∀ (L' : Matrix (Fin D) (Fin K) ℝ) (Γ' : Matrix (Fin K) (Fin T) ℝ),
          Γ' ∈ colStochasticSet (Fin K) (Fin T) → spaOneLoss X L Γ ≤ spaOneLoss X L' Γ' :=
  isSPAOneMinimizer_def X L Γ

/-- Any exact column-stochastic factorization `X = L * Γ` is a global SPA I minimizer. -/
theorem IsSPAOneMinimizer.of_mul_eq {D K T : ℕ} {X : Matrix (Fin D) (Fin T) ℝ}
    {L : Matrix (Fin D) (Fin K) ℝ} {Γ : Matrix (Fin K) (Fin T) ℝ}
    (hΓ : Γ ∈ colStochasticSet (Fin K) (Fin T)) (hX : X = L * Γ) :
    IsSPAOneMinimizer X L Γ := by
  rw [isSPAOneMinimizer_iff]
  refine ⟨hΓ, fun L' Γ' _ ↦ ?_⟩
  rw [spaOneLoss_eq_zero_iff.mpr hX]
  exact spaOneLoss_nonneg X L' Γ'

/-- `Γ` is an optimal barycentric coordinate matrix for data `X` with fixed landmark matrix `L` if
`Γ` is column-stochastic and minimizes `spaOneLoss X L` over `colStochasticSet (Fin K) (Fin T)`. -/
def IsFixedLandmarkSPAMinimizer {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) : Prop :=
  Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
    ∀ Γ' ∈ colStochasticSet (Fin K) (Fin T), spaOneLoss X L Γ ≤ spaOneLoss X L Γ'

/-- Definitional expansion of `Matrix.IsFixedLandmarkSPAMinimizer`. -/
theorem isFixedLandmarkSPAMinimizer_def {D K T : ℕ} (X : Matrix (Fin D) (Fin T) ℝ)
    (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ) :
    IsFixedLandmarkSPAMinimizer X L Γ ↔
      Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
        ∀ Γ' ∈ colStochasticSet (Fin K) (Fin T), spaOneLoss X L Γ ≤ spaOneLoss X L Γ' := by
  rw [IsFixedLandmarkSPAMinimizer]

@[simp, grind =]
theorem isFixedLandmarkSPAMinimizer_iff {D K T : ℕ} {X : Matrix (Fin D) (Fin T) ℝ}
    {L : Matrix (Fin D) (Fin K) ℝ} {Γ : Matrix (Fin K) (Fin T) ℝ} :
    IsFixedLandmarkSPAMinimizer X L Γ ↔
      Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
        ∀ Γ' ∈ colStochasticSet (Fin K) (Fin T), spaOneLoss X L Γ ≤ spaOneLoss X L Γ' :=
  isFixedLandmarkSPAMinimizer_def X L Γ

/-- Every global SPA I minimizer `(L, Γ)` is also a fixed-landmark minimizer for `L`. -/
theorem IsSPAOneMinimizer.isFixedLandmarkSPAMinimizer {D K T : ℕ}
    {X : Matrix (Fin D) (Fin T) ℝ} {L : Matrix (Fin D) (Fin K) ℝ}
    {Γ : Matrix (Fin K) (Fin T) ℝ} (h : IsSPAOneMinimizer X L Γ) :
    IsFixedLandmarkSPAMinimizer X L Γ :=
  ⟨h.1, fun Γ' hΓ' ↦ h.2 L Γ' hΓ'⟩

/-- For any nonempty landmark index (`K ≠ 0`), data matrix `X`, and fixed landmark matrix `L`,
there exists a column-stochastic coordinate matrix `Γ` minimizing `spaOneLoss X L`. -/
theorem exists_isFixedLandmarkSPAMinimizer {D K T : ℕ} [NeZero K]
    (X : Matrix (Fin D) (Fin T) ℝ) (L : Matrix (Fin D) (Fin K) ℝ) :
    ∃ Γ, IsFixedLandmarkSPAMinimizer X L Γ := by
  have hcont : Continuous fun Γ : Matrix (Fin K) (Fin T) ℝ ↦ spaOneLoss X L Γ := by
    rw [funext (spaOneLoss_def X L)]
    exact continuous_norm.comp (continuous_const.sub (continuous_const.matrix_mul continuous_id))
  obtain ⟨Γ, hΓ_mem, hΓ_min⟩ := isCompact_colStochasticSet.exists_isMinOn
    ⟨_, uniform_mem_colStochasticSet K (Fin T)⟩ hcont.continuousOn
  exact ⟨Γ, hΓ_mem, fun Γ' hΓ' ↦ hΓ_min hΓ'⟩

/-- When the number of landmarks exceeds the state dimension (`D < K`), any data matrix
`X : Matrix (Fin D) (Fin T) ℝ` admits a lossless column-stochastic SPA I factorization `X = L * Γ`
whose trailing `K - (D + 1)` landmark columns equal any prescribed `trailing` vectors. -/
theorem exists_lossless_spaOne_of_gt_dim {D K T : ℕ} (hDK : D < K)
    (X : Matrix (Fin D) (Fin T) ℝ) (trailing : Fin (K - (D + 1)) → Fin D → ℝ) :
    ∃ (L : Matrix (Fin D) (Fin K) ℝ) (Γ : Matrix (Fin K) (Fin T) ℝ),
      (∀ r : Fin (K - (D + 1)), L.col ⟨D + 1 + r.1, by omega⟩ = trailing r) ∧
        Γ ∈ colStochasticSet (Fin K) (Fin T) ∧
        X = L * Γ ∧
        IsSPAOneMinimizer X L Γ := by
  have hDK1 : D + 1 ≤ K := hDK
  let M : ℝ := 1 + ∑ t : Fin T, ∑ d : Fin D, |X d t|
  have hsum_nonneg : 0 ≤ ∑ t : Fin T, ∑ d : Fin D, |X d t| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have h2D1_pos : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
  let S : ℝ := (2 * (D : ℝ) + 1) * M
  have hS_pos : 0 < S := mul_pos h2D1_pos hM_pos
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hX_abs : ∀ (d : Fin D) (t : Fin T), |X d t| ≤ M := by
    intro d t
    have h1 : |X d t| ≤ ∑ d' : Fin D, |X d' t| :=
      Finset.single_le_sum (f := fun d' ↦ |X d' t|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)
    have h2 : ∑ d' : Fin D, |X d' t| ≤ ∑ t' : Fin T, ∑ d' : Fin D, |X d' t'| :=
      Finset.single_le_sum (f := fun t' ↦ ∑ d' : Fin D, |X d' t'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
    dsimp [M]
    linarith
  let eK : Fin ((D + 1) + (K - (D + 1))) ≃ Fin K := finCongr (Nat.add_sub_of_le hDK1)
  let L₀ : Matrix (Fin D) (Fin (D + 1)) ℝ :=
    Matrix.of fun d ↦ Fin.cases (-M) (fun d' ↦ -M + if d = d' then S else 0)
  let Γ₀ : Matrix (Fin (D + 1)) (Fin T) ℝ :=
    Matrix.of fun j t ↦
      Fin.cases (1 - ∑ d : Fin D, (X d t + M) / S) (fun d' ↦ (X d' t + M) / S) j
  let L : Matrix (Fin D) (Fin K) ℝ :=
    (Matrix.of fun d ↦ Fin.addCases (L₀ d) (fun r ↦ trailing r d)).submatrix id eK.symm
  let Γ : Matrix (Fin K) (Fin T) ℝ :=
    (Matrix.of fun j t ↦ Fin.addCases (fun j₀ ↦ Γ₀ j₀ t) (fun _ ↦ 0) j).submatrix eK.symm id
  have hΓ₀_nonneg : ∀ (j : Fin (D + 1)) (t : Fin T), 0 ≤ Γ₀ j t := by
    intro j t
    refine Fin.cases ?_ (fun d ↦ ?_) j
    · simp only [Γ₀, Matrix.of_apply, Fin.cases_zero]
      have h_upper : ∑ d : Fin D, (X d t + M) / S ≤ 1 := by
        calc ∑ d : Fin D, (X d t + M) / S
            ≤ ∑ _ : Fin D, (2 * M) / S := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              have hd : X d t ≤ M := (abs_le.mp (hX_abs d t)).2
              exact div_le_div_of_nonneg_right (by linarith) hS_pos.le
          _ = (D : ℝ) * ((2 * M) / S) := by simp
          _ = (2 * (D : ℝ) * M) / ((2 * (D : ℝ) + 1) * M) := by dsimp [S]; ring
          _ ≤ ((2 * (D : ℝ) + 1) * M) / ((2 * (D : ℝ) + 1) * M) := by
              refine div_le_div_of_nonneg_right ?_ hS_pos.le
              nlinarith
          _ = 1 := div_self hS_ne
      linarith
    · simp only [Γ₀, Matrix.of_apply, Fin.cases_succ]
      have hd : -M ≤ X d t := (abs_le.mp (hX_abs d t)).1
      exact div_nonneg (by linarith) hS_pos.le
  have hΓ_mem : Γ ∈ colStochasticSet (Fin K) (Fin T) := by
    rw [mem_colStochasticSet_iff]
    refine ⟨fun k t ↦ ?_, fun t ↦ ?_⟩
    · dsimp [Γ]
      refine Fin.addCases (fun j₀ ↦ ?_) (fun _ ↦ ?_) (eK.symm k)
      · simpa using hΓ₀_nonneg j₀ t
      · simp
    · have hcomp := Equiv.sum_comp eK.symm
        (fun j : Fin ((D + 1) + (K - (D + 1))) ↦
          Fin.addCases (motive := fun _ ↦ ℝ) (fun j₀ ↦ Γ₀ j₀ t) (fun _ ↦ 0) j)
      dsimp [Γ]
      rw [hcomp, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, add_zero,
        Fin.sum_univ_succ, Γ₀, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      ring
  have hX_eq : X = L * Γ := by
    ext i t
    rw [Matrix.mul_apply]
    have hcomp := Equiv.sum_comp eK.symm
      (fun j : Fin ((D + 1) + (K - (D + 1))) ↦
        Fin.addCases (motive := fun _ ↦ ℝ) (L₀ i) (fun r ↦ trailing r i) j *
          Fin.addCases (motive := fun _ ↦ ℝ) (fun j₀ ↦ Γ₀ j₀ t) (fun _ ↦ 0) j)
    dsimp [L, Γ]
    rw [hcomp, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero,
      Fin.sum_univ_succ, L₀, Γ₀, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    have hsucc : ∀ d : Fin D,
        (-M + if i = d then S else 0) * ((X d t + M) / S) =
          (-M) * ((X d t + M) / S) + (if i = d then S * ((X d t + M) / S) else 0) := by
      intro d
      split_ifs <;> ring
    simp_rw [hsucc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ i)).elim]
    have hcancel : S * ((X i t + M) / S) = X i t + M := mul_div_cancel₀ _ hS_ne
    linarith
  have h_trail : ∀ r : Fin (K - (D + 1)), L.col ⟨D + 1 + r.1, by omega⟩ = trailing r := by
    intro r
    ext d
    have heK : eK.symm ⟨D + 1 + r.1, by omega⟩ = Fin.natAdd (D + 1) r := by
      ext
      simp [eK]
    simp [L, col_apply, heK]
  exact ⟨L, Γ, h_trail, hΓ_mem, hX_eq, IsSPAOneMinimizer.of_mul_eq hΓ_mem hX_eq⟩

/-- For positive state dimension (`1 ≤ D`) and at least two landmarks (`1 < K`), no SPA I minimizer
`(L, Γ)` is unique: there exists a distinct pair `(L', Γ') ≠ (L, Γ)` achieving the identical
reconstruction `L' * Γ' = L * Γ` and hence also minimizing SPA I. -/
theorem exists_ne_isSPAOneMinimizer_of_one_lt {D K T : ℕ} (hD : 1 ≤ D) (hK : 1 < K)
    {X : Matrix (Fin D) (Fin T) ℝ} {L : Matrix (Fin D) (Fin K) ℝ}
    {Γ : Matrix (Fin K) (Fin T) ℝ} (h : IsSPAOneMinimizer X L Γ) :
    ∃ L' Γ', (L', Γ') ≠ (L, Γ) ∧ L' * Γ' = L * Γ ∧ IsSPAOneMinimizer X L' Γ' := by
  let d₀ : Fin D := ⟨0, by omega⟩
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  have hk₀₁ : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
  have hΓ_mem : Γ ∈ colStochasticSet (Fin K) (Fin T) := h.1
  rw [mem_colStochasticSet_iff] at hΓ_mem
  by_cases hcol : ∃ d : Fin D, L d k₀ ≠ L d k₁
  · obtain ⟨d, hd⟩ := hcol
    let σ : Equiv.Perm (Fin K) := Equiv.swap k₀ k₁
    let L' : Matrix (Fin D) (Fin K) ℝ := L.submatrix id σ
    let Γ' : Matrix (Fin K) (Fin T) ℝ := Γ.submatrix σ id
    have hL_ne : L' ≠ L := by
      intro h_eq
      have h_entry := congr_fun (congr_fun h_eq d) k₀
      simp only [L', submatrix_apply, id_eq, σ, Equiv.swap_apply_left] at h_entry
      exact hd h_entry.symm
    have hΓ'_mem : Γ' ∈ colStochasticSet (Fin K) (Fin T) := by
      rw [mem_colStochasticSet_iff]
      refine ⟨fun i t ↦ hΓ_mem.1 (σ i) t, fun t ↦ ?_⟩
      simpa [Γ', hΓ_mem.2 t] using Equiv.sum_comp σ (fun i ↦ Γ i t)
    have hmul : L' * Γ' = L * Γ := by
      ext i t
      simpa [L', Γ', Matrix.mul_apply] using Equiv.sum_comp σ (fun k ↦ L i k * Γ k t)
    refine ⟨L', Γ', fun hp ↦ hL_ne (Prod.mk.inj hp).1, hmul, ?_⟩
    rw [isSPAOneMinimizer_iff]
    refine ⟨hΓ'_mem, fun L'' Γ'' hΓ'' ↦ ?_⟩
    simpa [spaOneLoss_def, hmul] using h.2 L'' Γ'' hΓ''
  · push Not at hcol
    let L' : Matrix (Fin D) (Fin K) ℝ :=
      Matrix.of fun d k ↦ if d = d₀ ∧ k = k₀ then L d k + 1 else L d k
    let Γ' : Matrix (Fin K) (Fin T) ℝ :=
      Matrix.of fun k t ↦
        if k = k₀ then 0 else if k = k₁ then Γ k₀ t + Γ k₁ t else Γ k t
    have hL_ne : L' ≠ L := by
      intro h_eq
      have h_entry := congr_fun (congr_fun h_eq d₀) k₀
      simp [L'] at h_entry
    have hk₁_mem : k₁ ∈ (Finset.univ : Finset (Fin K)).erase k₀ :=
      Finset.mem_erase.mpr ⟨hk₀₁.symm, Finset.mem_univ k₁⟩
    have hΓ'_mem : Γ' ∈ colStochasticSet (Fin K) (Fin T) := by
      rw [mem_colStochasticSet_iff]
      refine ⟨fun k t ↦ ?_, fun t ↦ ?_⟩
      · dsimp [Γ']
        split_ifs
        · exact le_rfl
        · exact add_nonneg (hΓ_mem.1 k₀ t) (hΓ_mem.1 k₁ t)
        · exact hΓ_mem.1 k t
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ _ hk₁_mem]
        have h0 : Γ' k₀ t = 0 := by simp [Γ']
        have h1 : Γ' k₁ t = Γ k₀ t + Γ k₁ t := by simp [Γ', hk₀₁.symm]
        have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin K)).erase k₀).erase k₁, Γ' k t =
            ∑ k ∈ ((Finset.univ : Finset (Fin K)).erase k₀).erase k₁, Γ k t := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [Γ', hk0, hk1]
        have horig : Γ k₀ t + (Γ k₁ t +
            ∑ k ∈ ((Finset.univ : Finset (Fin K)).erase k₀).erase k₁, Γ k t) =
            ∑ k : Fin K, Γ k t := by
          rw [Finset.add_sum_erase ((Finset.univ : Finset (Fin K)).erase k₀) (fun k ↦ Γ k t)
              hk₁_mem,
            Finset.add_sum_erase (Finset.univ : Finset (Fin K)) (fun k ↦ Γ k t)
              (Finset.mem_univ k₀)]
        rw [h0, h1, hrest]
        linarith [hΓ_mem.2 t]
    have hmul : L' * Γ' = L * Γ := by
      ext d t
      rw [Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ hk₁_mem,
        ← Finset.add_sum_erase (Finset.univ : Finset (Fin K)) (fun k ↦ L d k * Γ k t)
          (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ (fun k ↦ L d k * Γ k t) hk₁_mem]
      have h0 : L' d k₀ * Γ' k₀ t = 0 := by simp [Γ']
      have h1 : L' d k₁ * Γ' k₁ t = L d k₀ * Γ k₀ t + L d k₁ * Γ k₁ t := by
        simp only [L', Γ', Matrix.of_apply, hk₀₁.symm, and_false, ↓reduceIte]
        rw [hcol d]
        ring
      have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin K)).erase k₀).erase k₁, L' d k * Γ' k t =
          ∑ k ∈ ((Finset.univ : Finset (Fin K)).erase k₀).erase k₁, L d k * Γ k t := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [L', Γ', hk0, hk1]
      rw [h0, h1, hrest]
      ring
    refine ⟨L', Γ', fun hp ↦ hL_ne (Prod.mk.inj hp).1, hmul, ?_⟩
    rw [isSPAOneMinimizer_iff]
    refine ⟨hΓ'_mem, fun L'' Γ'' hΓ'' ↦ ?_⟩
    simpa [spaOneLoss_def, hmul] using h.2 L'' Γ'' hΓ''

end SPAOne

/-! ### 3. Reference-coordinate barycentric projection -/

section BarycentricProjection

/-- The set of barycentric coordinates in `TauCeti.probVecSet K` minimizing the Euclidean `L²`
reconstruction error `‖x - L *ᵥ γ'‖₂` for state vector `x` and landmark matrix `L`. -/
def barycentricBestApproxSet {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) (x : Fin D → ℝ) :
    Set (Fin K → ℝ) :=
  {γ' ∈ TauCeti.probVecSet K |
    ∀ γ'' ∈ TauCeti.probVecSet K,
      ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ ≤ ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖}

/-- Definitional expansion of `Matrix.barycentricBestApproxSet`. -/
theorem barycentricBestApproxSet_def {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) (x : Fin D → ℝ) :
    barycentricBestApproxSet L x =
      {γ' ∈ TauCeti.probVecSet K |
        ∀ γ'' ∈ TauCeti.probVecSet K,
          ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ ≤ ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖} :=
  rfl

@[simp, grind =]
theorem mem_barycentricBestApproxSet_iff {D K : ℕ} {L : Matrix (Fin D) (Fin K) ℝ}
    {x : Fin D → ℝ} {γ' : Fin K → ℝ} :
    γ' ∈ barycentricBestApproxSet L x ↔
      γ' ∈ TauCeti.probVecSet K ∧
        ∀ γ'' ∈ TauCeti.probVecSet K,
          ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ ≤ ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖ :=
  Iff.rfl

private lemma continuous_barycentricError {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ)
    (x : Fin D → ℝ) :
    Continuous fun γ' : Fin K → ℝ ↦ ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ := by
  let toEuc : (Fin D → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin D) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin D ↦ ℝ).symm
  exact continuous_norm.comp
    (toEuc.continuous.comp (continuous_const.sub (continuous_mulVec_right L)))

/-- Whenever `K ≠ 0`, `Matrix.barycentricBestApproxSet L x` is nonempty. -/
theorem barycentricBestApproxSet_nonempty {D K : ℕ} [NeZero K]
    (L : Matrix (Fin D) (Fin K) ℝ) (x : Fin D → ℝ) :
    (barycentricBestApproxSet L x).Nonempty := by
  obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ := isCompact_probVecSet.exists_isMinOn
    ⟨_, TauCeti.uniform_mem_probVecSet⟩ (continuous_barycentricError L x).continuousOn
  exact ⟨γ₀, hγ₀_mem, fun γ'' hγ'' ↦ hγ₀_min hγ''⟩

/-- `Matrix.barycentricBestApproxSet L x` is closed in `Fin K → ℝ`. -/
theorem isClosed_barycentricBestApproxSet {D K : ℕ}
    (L : Matrix (Fin D) (Fin K) ℝ) (x : Fin D → ℝ) :
    IsClosed (barycentricBestApproxSet L x) := by
  have h_eq : barycentricBestApproxSet L x =
      TauCeti.probVecSet K ∩
        ⋂ γ'' ∈ TauCeti.probVecSet K,
          {γ' : Fin K → ℝ | ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ ≤ ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖} := by
    ext γ'
    simp only [mem_barycentricBestApproxSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_probVecSet.inter
    (isClosed_biInter fun γ'' _ ↦ isClosed_le (continuous_barycentricError L x) continuous_const)

/-- `Matrix.barycentricBestApproxSet L x` is convex. -/
theorem convex_barycentricBestApproxSet {D K : ℕ}
    (L : Matrix (Fin D) (Fin K) ℝ) (x : Fin D → ℝ) :
    Convex ℝ (barycentricBestApproxSet L x) := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  rw [mem_barycentricBestApproxSet_iff] at hγ₁ hγ₂ ⊢
  refine ⟨TauCeti.convex_probVecSet hγ₁.1 hγ₂.1 ha hb hab, fun γ'' hγ'' ↦ ?_⟩
  have h_aff : x - L *ᵥ (a • γ₁ + b • γ₂) = a • (x - L *ᵥ γ₁) + b • (x - L *ᵥ γ₂) := by
    calc x - L *ᵥ (a • γ₁ + b • γ₂)
        = (a + b) • x - (a • (L *ᵥ γ₁) + b • (L *ᵥ γ₂)) := by
            rw [hab, one_smul, mulVec_add, mulVec_smul, mulVec_smul]
      _ = a • (x - L *ᵥ γ₁) + b • (x - L *ᵥ γ₂) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
  let toEuc : (Fin D → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm.toLinearMap
  have h_lp : WithLp.toLp 2 (x - L *ᵥ (a • γ₁ + b • γ₂)) =
      a • WithLp.toLp 2 (x - L *ᵥ γ₁) + b • WithLp.toLp 2 (x - L *ᵥ γ₂) := by
    change toEuc (x - L *ᵥ (a • γ₁ + b • γ₂)) = _
    rw [h_aff, map_add, map_smul, map_smul]
    rfl
  rw [h_lp]
  calc ‖a • WithLp.toLp 2 (x - L *ᵥ γ₁) + b • WithLp.toLp 2 (x - L *ᵥ γ₂)‖
      ≤ ‖a • WithLp.toLp 2 (x - L *ᵥ γ₁)‖ + ‖b • WithLp.toLp 2 (x - L *ᵥ γ₂)‖ :=
        norm_add_le _ _
    _ = a * ‖WithLp.toLp 2 (x - L *ᵥ γ₁)‖ + b * ‖WithLp.toLp 2 (x - L *ᵥ γ₂)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖ + b * ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hγ₁.2 γ'' hγ'') ha)
          (mul_le_mul_of_nonneg_left (hγ₂.2 γ'' hγ'') hb)
    _ = (a + b) * ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖ := by ring
    _ = ‖WithLp.toLp 2 (x - L *ᵥ γ'')‖ := by rw [hab, one_mul]

/-- When `x` lies in the convex hull of the columns of `L`, `Matrix.barycentricBestApproxSet L x`
coincides with the exact representation fiber `{γ' ∈ TauCeti.probVecSet K | L *ᵥ γ' = x}`. -/
theorem barycentricBestApproxSet_eq_fiber_of_mem_convexHull {D K : ℕ}
    {L : Matrix (Fin D) (Fin K) ℝ} {x : Fin D → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range L.col)) :
    barycentricBestApproxSet L x = {γ' ∈ TauCeti.probVecSet K | L *ᵥ γ' = x} := by
  obtain ⟨γ₀, hγ₀, hLγ₀⟩ := (mem_convexHull_range_col_iff_exists_probVecSet L x).mp hx
  ext γ'
  simp only [mem_barycentricBestApproxSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hγ', hmin⟩ ↦ ⟨hγ', ?_⟩, fun ⟨hγ', h_eq⟩ ↦ ⟨hγ', fun γ'' _ ↦ ?_⟩⟩
  · have hle : ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ ≤ 0 := by
      simpa [hLγ₀] using hmin γ₀ hγ₀
    have hzero : ‖WithLp.toLp 2 (x - L *ᵥ γ')‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hsub : x - L *ᵥ γ' = 0 :=
      WithLp.toLp_injective 2 (norm_eq_zero.mp hzero)
    exact (sub_eq_zero.mp hsub).symm
  · simp [h_eq]

/-- For `K ≠ 0`, any point `x : Fin D → ℝ`, and any reference coordinate `γ : Fin K → ℝ`, there
exists a unique best-approximating barycentric coordinate `γ₀ ∈ barycentricBestApproxSet L x`
minimizing the Euclidean `L²` distance `‖γ - γ₀‖₂`. -/
theorem existsUnique_barycentricProj {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (x : Fin D → ℝ) (γ : Fin K → ℝ) :
    ∃! γ₀ : Fin K → ℝ,
      γ₀ ∈ barycentricBestApproxSet L x ∧
        ∀ γ' ∈ barycentricBestApproxSet L x,
          ‖WithLp.toLp 2 (γ - γ₀)‖ ≤ ‖WithLp.toLp 2 (γ - γ')‖ := by
  let e : (Fin K → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin K) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K ↦ ℝ).symm
  let S : Set (EuclideanSpace ℝ (Fin K)) := e '' barycentricBestApproxSet L x
  have hS_ne : S.Nonempty := (barycentricBestApproxSet_nonempty L x).image e
  have hS_closed : IsClosed S :=
    e.toHomeomorph.isClosed_image.mpr (isClosed_barycentricBestApproxSet L x)
  have hS_conv : Convex ℝ S :=
    (convex_barycentricBestApproxSet L x).linear_image e.toLinearMap
  have h_bdd : BddBelow (Set.range fun w : S ↦ ‖e γ - w‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have h_iInf_iff : ∀ {v : EuclideanSpace ℝ (Fin K)}, v ∈ S →
      (‖e γ - v‖ = ⨅ w : S, ‖e γ - w‖ ↔ ∀ w ∈ S, ‖e γ - v‖ ≤ ‖e γ - w‖) := by
    intro v hv
    let : Nonempty S := ⟨⟨v, hv⟩⟩
    exact ⟨fun heq w hw ↦ heq ▸ ciInf_le h_bdd ⟨w, hw⟩,
      fun hle ↦ le_antisymm (le_ciInf fun w ↦ hle w.1 w.2) (ciInf_le h_bdd ⟨v, hv⟩)⟩
  obtain ⟨v₀, hv₀S, hv₀_iInf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hS_ne hS_closed.isComplete hS_conv (e γ)
  obtain ⟨γ₀, hγ₀_mem, rfl⟩ := hv₀S
  refine ⟨γ₀, ⟨hγ₀_mem, fun γ' hγ' ↦ ?_⟩, fun γ₁ ⟨hγ₁_mem, hγ₁_le⟩ ↦ ?_⟩
  · have hle := (h_iInf_iff ⟨γ₀, hγ₀_mem, rfl⟩).mp hv₀_iInf (e γ') ⟨γ', hγ', rfl⟩
    simpa [e, map_sub] using hle
  · have hv₁S : e γ₁ ∈ S := ⟨γ₁, hγ₁_mem, rfl⟩
    have hv₁_iInf : ‖e γ - e γ₁‖ = ⨅ w : S, ‖e γ - w‖ := by
      rw [h_iInf_iff hv₁S]
      rintro _ ⟨γ', hγ', rfl⟩
      simpa [e, map_sub] using hγ₁_le γ' hγ'
    have hin₀ : ⟪e γ - e γ₀, e γ₁ - e γ₀⟫ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hS_conv ⟨γ₀, hγ₀_mem, rfl⟩).mp hv₀_iInf
        (e γ₁) hv₁S
    have hin₁ : ⟪e γ - e γ₁, e γ₀ - e γ₁⟫ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hS_conv hv₁S).mp hv₁_iInf
        (e γ₀) ⟨γ₀, hγ₀_mem, rfl⟩
    have hsq_le : ‖e γ₁ - e γ₀‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hdiff : e γ₁ - e γ₀ = (e γ - e γ₀) - (e γ - e γ₁) := by abel
      have hneg : e γ₀ - e γ₁ = -(e γ₁ - e γ₀) := by abel
      rw [hneg, inner_neg_right] at hin₁
      calc ⟪e γ₁ - e γ₀, e γ₁ - e γ₀⟫
          = ⟪(e γ - e γ₀) - (e γ - e γ₁), e γ₁ - e γ₀⟫ := by nth_rw 1 [hdiff]
        _ = ⟪e γ - e γ₀, e γ₁ - e γ₀⟫ - ⟪e γ - e γ₁, e γ₁ - e γ₀⟫ := inner_sub_left _ _ _
        _ ≤ 0 := by linarith
    have hnorm_zero : ‖e γ₁ - e γ₀‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    exact e.injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero))

/-- The reference-coordinate barycentric projection `ρ_L(x, γ)`, returning the unique coordinate
vector in `Matrix.barycentricBestApproxSet L x` closest in Euclidean `L²` norm to the reference
coordinate `γ`. -/
noncomputable def barycentricProj {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (x : Fin D → ℝ) (γ : Fin K → ℝ) : Fin K → ℝ :=
  (existsUnique_barycentricProj L x γ).choose

/-- `Matrix.barycentricProj L x γ` belongs to `Matrix.barycentricBestApproxSet L x`. -/
theorem barycentricProj_mem_bestApproxSet {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (x : Fin D → ℝ) (γ : Fin K → ℝ) :
    barycentricProj L x γ ∈ barycentricBestApproxSet L x :=
  (existsUnique_barycentricProj L x γ).choose_spec.1.1

/-- `Matrix.barycentricProj L x γ` belongs to the standard probability simplex
`TauCeti.probVecSet K`. -/
theorem barycentricProj_mem_probVecSet {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (x : Fin D → ℝ) (γ : Fin K → ℝ) :
    barycentricProj L x γ ∈ TauCeti.probVecSet K :=
  (barycentricProj_mem_bestApproxSet L x γ).1

/-- `Matrix.barycentricProj L x γ` minimizes the `L²` distance to `γ` over all
`γ' ∈ Matrix.barycentricBestApproxSet L x`. -/
theorem norm_sub_barycentricProj_le {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (x : Fin D → ℝ) (γ : Fin K → ℝ) {γ' : Fin K → ℝ}
    (hγ' : γ' ∈ barycentricBestApproxSet L x) :
    ‖WithLp.toLp 2 (γ - barycentricProj L x γ)‖ ≤ ‖WithLp.toLp 2 (γ - γ')‖ :=
  (existsUnique_barycentricProj L x γ).choose_spec.1.2 γ' hγ'

/-- Characterization of `Matrix.barycentricProj L x γ` as the unique `L²`-closest element in
`Matrix.barycentricBestApproxSet L x`. -/
theorem barycentricProj_eq_iff {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (x : Fin D → ℝ) (γ γ₀ : Fin K → ℝ) :
    barycentricProj L x γ = γ₀ ↔
      γ₀ ∈ barycentricBestApproxSet L x ∧
        ∀ γ' ∈ barycentricBestApproxSet L x,
          ‖WithLp.toLp 2 (γ - γ₀)‖ ≤ ‖WithLp.toLp 2 (γ - γ')‖ := by
  constructor
  · rintro rfl
    exact ⟨barycentricProj_mem_bestApproxSet L x γ,
      fun γ' hγ' ↦ norm_sub_barycentricProj_le L x γ hγ'⟩
  · intro h
    exact ((existsUnique_barycentricProj L x γ).choose_spec.2 γ₀ h).symm

/-- Whenever `x` lies in the convex hull of the columns of `L`, `Matrix.barycentricProj L x γ`
reconstructs `x` without loss: `L *ᵥ barycentricProj L x γ = x`. -/
theorem mulVec_barycentricProj_of_mem_convexHull {D K : ℕ}
    {L : Matrix (Fin D) (Fin K) ℝ} [NeZero K] {x : Fin D → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range L.col)) (γ : Fin K → ℝ) :
    L *ᵥ barycentricProj L x γ = x := by
  have hmem := barycentricProj_mem_bestApproxSet L x γ
  rw [barycentricBestApproxSet_eq_fiber_of_mem_convexHull hx] at hmem
  exact hmem.2

/-- If `γ ∈ TauCeti.probVecSet K` already satisfies `L *ᵥ γ = x`, then projecting `x` with
reference coordinate `γ` returns `γ` itself. -/
theorem barycentricProj_self_of_mulVec_eq {D K : ℕ}
    {L : Matrix (Fin D) (Fin K) ℝ} [NeZero K] {x : Fin D → ℝ} {γ : Fin K → ℝ}
    (hγ : γ ∈ TauCeti.probVecSet K) (hx : L *ᵥ γ = x) :
    barycentricProj L x γ = γ := by
  rw [barycentricProj_eq_iff]
  have hx_conv : x ∈ convexHull ℝ (Set.range L.col) :=
    (mem_convexHull_range_col_iff_exists_probVecSet L x).mpr ⟨γ, hγ, hx⟩
  rw [barycentricBestApproxSet_eq_fiber_of_mem_convexHull hx_conv]
  exact ⟨⟨hγ, hx⟩, fun γ' _ ↦ by simp⟩

end BarycentricProjection

/-! ### 4. Induced barycentric dynamics and SPA II transition estimation -/

section DynamicsAndSPATwo

/-- Autonomous one-step induced barycentric dynamics `v(γ) = ρ_L(F(L *ᵥ γ), γ)` for a discrete-time
dynamical system `X_t = F(X_{t-1})` and landmark matrix `L`. -/
noncomputable def barycentricStep {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (F : (Fin D → ℝ) → (Fin D → ℝ)) (γ : Fin K → ℝ) : Fin K → ℝ :=
  barycentricProj L (F (L *ᵥ γ)) γ

/-- Definitional expansion of `Matrix.barycentricStep`. -/
theorem barycentricStep_def {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (F : (Fin D → ℝ) → (Fin D → ℝ)) (γ : Fin K → ℝ) :
    barycentricStep L F γ = barycentricProj L (F (L *ᵥ γ)) γ :=
  rfl

/-- `Matrix.barycentricStep L F` preserves `TauCeti.probVecSet K`. -/
theorem barycentricStep_mem_probVecSet {D K : ℕ} (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K]
    (F : (Fin D → ℝ) → (Fin D → ℝ)) (γ : Fin K → ℝ) :
    barycentricStep L F γ ∈ TauCeti.probVecSet K :=
  barycentricProj_mem_probVecSet L (F (L *ᵥ γ)) γ

/-- Under lossless reconstruction `xPrev = L *ᵥ γPrev` and state evolution `xCurr = F xPrev`, the
reference-coordinate update `barycentricProj L xCurr γPrev` depends solely on `γPrev` via
`barycentricStep L F γPrev`. -/
theorem barycentricProj_step_eq_barycentricStep {D K : ℕ}
    (L : Matrix (Fin D) (Fin K) ℝ) [NeZero K] (F : (Fin D → ℝ) → (Fin D → ℝ))
    {xPrev xCurr : Fin D → ℝ} {γPrev : Fin K → ℝ}
    (hx_prev : xPrev = L *ᵥ γPrev) (hx_curr : xCurr = F xPrev) :
    barycentricProj L xCurr γPrev = barycentricStep L F γPrev := by
  rw [hx_curr, hx_prev, barycentricStep_def]

/-- Whenever `F (L *ᵥ γ)` lies in the convex hull of the columns of `L`, pushing
`Matrix.barycentricStep L F γ` back to state space recovers `F (L *ᵥ γ)` exactly. -/
theorem mulVec_barycentricStep_of_mem_convexHull {D K : ℕ}
    {L : Matrix (Fin D) (Fin K) ℝ} [NeZero K] {F : (Fin D → ℝ) → (Fin D → ℝ)}
    {γ : Fin K → ℝ} (hF : F (L *ᵥ γ) ∈ convexHull ℝ (Set.range L.col)) :
    L *ᵥ barycentricStep L F γ = F (L *ᵥ γ) := by
  rw [barycentricStep_def]
  exact mulVec_barycentricProj_of_mem_convexHull hF γ

/-- Coupled one-step barycentric update `w(γX, γY) = ρ_{LY}(H(LY *ᵥ γY, LX *ᵥ γX), γY)` for a
forced process `Y_t = H(Y_{t-1}, X_{t-1})`. -/
noncomputable def coupledBarycentricStep {D E KX KY : ℕ}
    (LX : Matrix (Fin D) (Fin KX) ℝ) (LY : Matrix (Fin E) (Fin KY) ℝ) [NeZero KY]
    (H : (Fin E → ℝ) → (Fin D → ℝ) → (Fin E → ℝ))
    (γX : Fin KX → ℝ) (γY : Fin KY → ℝ) : Fin KY → ℝ :=
  barycentricProj LY (H (LY *ᵥ γY) (LX *ᵥ γX)) γY

/-- Definitional expansion of `Matrix.coupledBarycentricStep`. -/
theorem coupledBarycentricStep_def {D E KX KY : ℕ}
    (LX : Matrix (Fin D) (Fin KX) ℝ) (LY : Matrix (Fin E) (Fin KY) ℝ) [NeZero KY]
    (H : (Fin E → ℝ) → (Fin D → ℝ) → (Fin E → ℝ))
    (γX : Fin KX → ℝ) (γY : Fin KY → ℝ) :
    coupledBarycentricStep LX LY H γX γY = barycentricProj LY (H (LY *ᵥ γY) (LX *ᵥ γX)) γY :=
  rfl

/-- `Matrix.coupledBarycentricStep` maps into `TauCeti.probVecSet KY`. -/
theorem coupledBarycentricStep_mem_probVecSet {D E KX KY : ℕ}
    (LX : Matrix (Fin D) (Fin KX) ℝ) (LY : Matrix (Fin E) (Fin KY) ℝ) [NeZero KY]
    (H : (Fin E → ℝ) → (Fin D → ℝ) → (Fin E → ℝ))
    (γX : Fin KX → ℝ) (γY : Fin KY → ℝ) :
    coupledBarycentricStep LX LY H γX γY ∈ TauCeti.probVecSet KY :=
  barycentricProj_mem_probVecSet LY _ γY

/-- Under lossless reconstructions `xPrev = LX *ᵥ γX` and `yPrev = LY *ᵥ γY` together with coupled
evolution `yCurr = H yPrev xPrev`, the target coordinate update equals
`coupledBarycentricStep LX LY H γX γY`. -/
theorem barycentricProj_coupled_eq_coupledBarycentricStep {D E KX KY : ℕ}
    (LX : Matrix (Fin D) (Fin KX) ℝ) (LY : Matrix (Fin E) (Fin KY) ℝ) [NeZero KY]
    (H : (Fin E → ℝ) → (Fin D → ℝ) → (Fin E → ℝ))
    {xPrev : Fin D → ℝ} {yPrev yCurr : Fin E → ℝ}
    {γX : Fin KX → ℝ} {γY : Fin KY → ℝ}
    (hx_prev : xPrev = LX *ᵥ γX) (hy_prev : yPrev = LY *ᵥ γY)
    (hy_curr : yCurr = H yPrev xPrev) :
    barycentricProj LY yCurr γY = coupledBarycentricStep LX LY H γX γY := by
  rw [hy_curr, hy_prev, hx_prev, coupledBarycentricStep_def]

/-- Whenever `H (LY *ᵥ γY) (LX *ᵥ γX)` lies in the convex hull of the columns of `LY`, pushing
`Matrix.coupledBarycentricStep LX LY H γX γY` back by `LY` recovers `H (LY *ᵥ γY) (LX *ᵥ γX)`. -/
theorem mulVec_coupledBarycentricStep_of_mem_convexHull {D E KX KY : ℕ}
    {LX : Matrix (Fin D) (Fin KX) ℝ} {LY : Matrix (Fin E) (Fin KY) ℝ} [NeZero KY]
    {H : (Fin E → ℝ) → (Fin D → ℝ) → (Fin E → ℝ)}
    {γX : Fin KX → ℝ} {γY : Fin KY → ℝ}
    (hH : H (LY *ᵥ γY) (LX *ᵥ γX) ∈ convexHull ℝ (Set.range LY.col)) :
    LY *ᵥ coupledBarycentricStep LX LY H γX γY = H (LY *ᵥ γY) (LX *ᵥ γX) := by
  rw [coupledBarycentricStep_def]
  exact mulVec_barycentricProj_of_mem_convexHull hH γY

/-- The SPA II Frobenius prediction loss `‖ΓY - Λ * ΓX‖_F` of a linear transition matrix `Λ`
between barycentric coordinate matrices `ΓX` and `ΓY`. -/
noncomputable def spaTwoLoss {KX KY : ℕ} {m : Type*} [Fintype m]
    (ΓY : Matrix (Fin KY) m ℝ) (ΓX : Matrix (Fin KX) m ℝ)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) : ℝ :=
  ‖ΓY - Λ * ΓX‖

/-- Definitional expansion of `Matrix.spaTwoLoss`. -/
theorem spaTwoLoss_def {KX KY : ℕ} {m : Type*} [Fintype m]
    (ΓY : Matrix (Fin KY) m ℝ) (ΓX : Matrix (Fin KX) m ℝ)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    spaTwoLoss ΓY ΓX Λ = ‖ΓY - Λ * ΓX‖ :=
  rfl

/-- `Matrix.spaTwoLoss` is nonnegative. -/
theorem spaTwoLoss_nonneg {KX KY : ℕ} {m : Type*} [Fintype m]
    (ΓY : Matrix (Fin KY) m ℝ) (ΓX : Matrix (Fin KX) m ℝ)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    0 ≤ spaTwoLoss ΓY ΓX Λ :=
  norm_nonneg _

@[simp, grind =]
theorem spaTwoLoss_eq_zero_iff {KX KY : ℕ} {m : Type*} [Fintype m]
    {ΓY : Matrix (Fin KY) m ℝ} {ΓX : Matrix (Fin KX) m ℝ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} :
    spaTwoLoss ΓY ΓX Λ = 0 ↔ ΓY = Λ * ΓX := by
  rw [spaTwoLoss_def, norm_eq_zero, sub_eq_zero]

/-- `Λ` is an optimal SPA II column-stochastic transition matrix from `ΓX` to `ΓY` if `Λ` lies in
`Matrix.colStochasticSet (Fin KY) (Fin KX)` and minimizes `Matrix.spaTwoLoss ΓY ΓX`. -/
def IsSPATwoMinimizer {KX KY : ℕ} {m : Type*} [Fintype m]
    (ΓY : Matrix (Fin KY) m ℝ) (ΓX : Matrix (Fin KX) m ℝ)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) : Prop :=
  Λ ∈ colStochasticSet (Fin KY) (Fin KX) ∧
    ∀ Λ' ∈ colStochasticSet (Fin KY) (Fin KX), spaTwoLoss ΓY ΓX Λ ≤ spaTwoLoss ΓY ΓX Λ'

/-- Definitional expansion of `Matrix.IsSPATwoMinimizer`. -/
theorem isSPATwoMinimizer_def {KX KY : ℕ} {m : Type*} [Fintype m]
    (ΓY : Matrix (Fin KY) m ℝ) (ΓX : Matrix (Fin KX) m ℝ)
    (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    IsSPATwoMinimizer ΓY ΓX Λ ↔
      Λ ∈ colStochasticSet (Fin KY) (Fin KX) ∧
        ∀ Λ' ∈ colStochasticSet (Fin KY) (Fin KX),
          spaTwoLoss ΓY ΓX Λ ≤ spaTwoLoss ΓY ΓX Λ' := by
  rw [IsSPATwoMinimizer]

@[simp, grind =]
theorem isSPATwoMinimizer_iff {KX KY : ℕ} {m : Type*} [Fintype m]
    {ΓY : Matrix (Fin KY) m ℝ} {ΓX : Matrix (Fin KX) m ℝ}
    {Λ : Matrix (Fin KY) (Fin KX) ℝ} :
    IsSPATwoMinimizer ΓY ΓX Λ ↔
      Λ ∈ colStochasticSet (Fin KY) (Fin KX) ∧
        ∀ Λ' ∈ colStochasticSet (Fin KY) (Fin KX),
          spaTwoLoss ΓY ΓX Λ ≤ spaTwoLoss ΓY ΓX Λ' :=
  isSPATwoMinimizer_def ΓY ΓX Λ

/-- Whenever `KY ≠ 0`, any pair of coordinate matrices `(ΓY, ΓX)` admits an optimal
column-stochastic SPA II transition matrix `Λ`. -/
theorem exists_isSPATwoMinimizer {KX KY : ℕ} {m : Type*} [Fintype m] [NeZero KY]
    (ΓY : Matrix (Fin KY) m ℝ) (ΓX : Matrix (Fin KX) m ℝ) :
    ∃ Λ, IsSPATwoMinimizer ΓY ΓX Λ := by
  have hcont : Continuous fun Λ : Matrix (Fin KY) (Fin KX) ℝ ↦ spaTwoLoss ΓY ΓX Λ := by
    rw [funext (spaTwoLoss_def ΓY ΓX)]
    exact continuous_norm.comp (continuous_const.sub (continuous_id.matrix_mul continuous_const))
  obtain ⟨Λ, hΛ_mem, hΛ_min⟩ := isCompact_colStochasticSet.exists_isMinOn
    ⟨_, uniform_mem_colStochasticSet KY (Fin KX)⟩ hcont.continuousOn
  exact ⟨Λ, hΛ_mem, fun Λ' hΛ' ↦ hΛ_min hΛ'⟩

/-- Source trajectory window matrix `[γX_0 | ⋯ | γX_{T - τ - 1}]` for time-lagged SPA II model
estimation over horizon `T` with shift `τ`. -/
def lagSourceMatrix {KX : ℕ} (γX : ℕ → Fin KX → ℝ) (τ T : ℕ) :
    Matrix (Fin KX) (Fin (T - τ)) ℝ :=
  Matrix.of fun i s ↦ γX s.1 i

/-- Definitional expansion of `Matrix.lagSourceMatrix`. -/
theorem lagSourceMatrix_def {KX : ℕ} (γX : ℕ → Fin KX → ℝ) (τ T : ℕ) :
    lagSourceMatrix γX τ T = Matrix.of fun i s ↦ γX s.1 i :=
  rfl

@[simp, grind =]
theorem lagSourceMatrix_apply {KX : ℕ} (γX : ℕ → Fin KX → ℝ) (τ T : ℕ)
    (i : Fin KX) (s : Fin (T - τ)) :
    lagSourceMatrix γX τ T i s = γX s.1 i :=
  rfl

@[simp, grind =]
theorem lagSourceMatrix_col {KX : ℕ} (γX : ℕ → Fin KX → ℝ) (τ T : ℕ) (s : Fin (T - τ)) :
    (lagSourceMatrix γX τ T).col s = γX s.1 :=
  rfl

/-- If every vector along `γX` lies in `TauCeti.probVecSet KX`, then `Matrix.lagSourceMatrix γX τ T`
is column-stochastic. -/
theorem lagSourceMatrix_mem_colStochasticSet {KX : ℕ} {γX : ℕ → Fin KX → ℝ}
    (hγX : ∀ t, γX t ∈ TauCeti.probVecSet KX) (τ T : ℕ) :
    lagSourceMatrix γX τ T ∈ colStochasticSet (Fin KX) (Fin (T - τ)) := by
  rw [mem_colStochasticSet_iff_col_mem_probVecSet]
  intro s
  exact hγX s.1

/-- Target trajectory window matrix `[γY_τ | ⋯ | γY_{T - 1}]` for time-lagged SPA II model
estimation over horizon `T` with shift `τ`. -/
def lagTargetMatrix {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (τ T : ℕ) :
    Matrix (Fin KY) (Fin (T - τ)) ℝ :=
  Matrix.of fun i s ↦ γY (s.1 + τ) i

/-- Definitional expansion of `Matrix.lagTargetMatrix`. -/
theorem lagTargetMatrix_def {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (τ T : ℕ) :
    lagTargetMatrix γY τ T = Matrix.of fun i s ↦ γY (s.1 + τ) i :=
  rfl

@[simp, grind =]
theorem lagTargetMatrix_apply {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (τ T : ℕ)
    (i : Fin KY) (s : Fin (T - τ)) :
    lagTargetMatrix γY τ T i s = γY (s.1 + τ) i :=
  rfl

@[simp, grind =]
theorem lagTargetMatrix_col {KY : ℕ} (γY : ℕ → Fin KY → ℝ) (τ T : ℕ) (s : Fin (T - τ)) :
    (lagTargetMatrix γY τ T).col s = γY (s.1 + τ) :=
  rfl

/-- If every vector along `γY` lies in `TauCeti.probVecSet KY`, then `Matrix.lagTargetMatrix γY τ T`
is column-stochastic. -/
theorem lagTargetMatrix_mem_colStochasticSet {KY : ℕ} {γY : ℕ → Fin KY → ℝ}
    (hγY : ∀ t, γY t ∈ TauCeti.probVecSet KY) (τ T : ℕ) :
    lagTargetMatrix γY τ T ∈ colStochasticSet (Fin KY) (Fin (T - τ)) := by
  rw [mem_colStochasticSet_iff_col_mem_probVecSet]
  intro s
  exact hγY (s.1 + τ)

/-- Zero SPA II prediction loss on the `τ`-lagged window holds if and only if `Λ` propagates each
source coordinate `γX s` exactly to `γY (s + τ)` across the window `s < T - τ`. -/
theorem spaTwoLoss_lag_eq_zero_iff {KX KY : ℕ} (γY : ℕ → Fin KY → ℝ) (γX : ℕ → Fin KX → ℝ)
    (τ T : ℕ) (Λ : Matrix (Fin KY) (Fin KX) ℝ) :
    spaTwoLoss (lagTargetMatrix γY τ T) (lagSourceMatrix γX τ T) Λ = 0 ↔
      ∀ s : Fin (T - τ), γY (s.1 + τ) = Λ *ᵥ γX s.1 := by
  rw [spaTwoLoss_eq_zero_iff]
  constructor
  · intro h s
    ext i
    have hi := congr_fun (congr_fun h i) s
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hi
  · intro h
    ext i s
    have hi := congr_fun (h s) i
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hi

end DynamicsAndSPATwo

/-! ### 5. Unit-square `D = 2, K = 4` barycentric witness -/

section SquarePolytopeWitness

/-- Landmark matrix `L ∈ ℝ^{2 × 4}` whose four columns are the unit-square vertices `(0, 0)`,
`(1, 0)`, `(0, 1)`, and `(1, 1)` in `ℝ²`. -/
def squareLandmarks : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun d k ↦
    if d = 0 then (if k = 1 ∨ k = 3 then 1 else 0)
    else (if k = 2 ∨ k = 3 then 1 else 0)

/-- Definitional expansion of `Matrix.squareLandmarks`. -/
theorem squareLandmarks_def :
    squareLandmarks =
      Matrix.of fun d k ↦
        if d = 0 then (if k = 1 ∨ k = 3 then 1 else 0)
        else (if k = 2 ∨ k = 3 then 1 else 0) :=
  rfl

@[simp, grind =]
theorem squareLandmarks_apply (d : Fin 2) (k : Fin 4) :
    squareLandmarks d k =
      if d = 0 then (if k = 1 ∨ k = 3 then 1 else 0)
      else (if k = 2 ∨ k = 3 then 1 else 0) :=
  rfl

/-- Center `(1/2, 1/2)` of the unit square in `ℝ²`. -/
noncomputable def squareCenter : Fin 2 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `Matrix.squareCenter`. -/
theorem squareCenter_def : squareCenter = fun _ ↦ (1 / 2 : ℝ) :=
  rfl

@[simp, grind =]
theorem squareCenter_apply (d : Fin 2) : squareCenter d = 1 / 2 :=
  rfl

/-- The unit-square center `(1/2, 1/2)` admits distinct exact barycentric coordinate vectors in
`TauCeti.probVecSet 4` with respect to `Matrix.squareLandmarks` (for instance the two opposite
diagonal averages `(1/2, 0, 0, 1/2)` and `(0, 1/2, 1/2, 0)`). -/
theorem exists_ne_probVecSet_mulVec_squareLandmarks_eq_squareCenter :
    ∃ γ₁ ∈ TauCeti.probVecSet 4, ∃ γ₂ ∈ TauCeti.probVecSet 4,
      γ₁ ≠ γ₂ ∧ squareLandmarks *ᵥ γ₁ = squareCenter ∧ squareLandmarks *ᵥ γ₂ = squareCenter := by
  let γ₁ : Fin 4 → ℝ := ![1 / 2, 0, 0, 1 / 2]
  let γ₂ : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 0]
  have hγ₁ : γ₁ ∈ TauCeti.probVecSet 4 := by
    rw [TauCeti.mem_probVecSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [γ₁]
    · norm_num [Fin.sum_univ_four, γ₁]
  have hγ₂ : γ₂ ∈ TauCeti.probVecSet 4 := by
    rw [TauCeti.mem_probVecSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [γ₂]
    · norm_num [Fin.sum_univ_four, γ₂]
  have hne : γ₁ ≠ γ₂ := by
    intro h
    have h0 := congr_fun h 0
    norm_num [γ₁, γ₂] at h0
  have hmul₁ : squareLandmarks *ᵥ γ₁ = squareCenter := by
    ext d
    fin_cases d <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, γ₁]
  have hmul₂ : squareLandmarks *ᵥ γ₂ = squareCenter := by
    ext d
    fin_cases d <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, γ₂]
  exact ⟨γ₁, hγ₁, γ₂, hγ₂, hne, hmul₁, hmul₂⟩

/-- From reference coordinate `(1, 0, 0, 0)`, the reference-coordinate barycentric projection of
`Matrix.squareCenter` with respect to `Matrix.squareLandmarks` uniquely selects `(1/2, 0, 0, 1/2)`.
-/
theorem barycentricProj_squareLandmarks_squareCenter :
    barycentricProj squareLandmarks squareCenter ![1, 0, 0, 0] = ![1 / 2, 0, 0, 1 / 2] := by
  let γStar : Fin 4 → ℝ := ![1 / 2, 0, 0, 1 / 2]
  have hγStar_prob : γStar ∈ TauCeti.probVecSet 4 := by
    rw [TauCeti.mem_probVecSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [γStar]
    · norm_num [Fin.sum_univ_four, γStar]
  have hγStar_eq : squareLandmarks *ᵥ γStar = squareCenter := by
    ext d
    fin_cases d <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, γStar]
  have h_conv : squareCenter ∈ convexHull ℝ (Set.range squareLandmarks.col) :=
    (mem_convexHull_range_col_iff_exists_probVecSet squareLandmarks squareCenter).mpr
      ⟨γStar, hγStar_prob, hγStar_eq⟩
  rw [barycentricProj_eq_iff, barycentricBestApproxSet_eq_fiber_of_mem_convexHull h_conv]
  refine ⟨⟨hγStar_prob, hγStar_eq⟩, fun γ' ⟨hγ'_prob, hγ'_eq⟩ ↦ ?_⟩
  rw [TauCeti.mem_probVecSet_iff] at hγ'_prob
  have hsum : γ' 0 + γ' 1 + γ' 2 + γ' 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hγ'_prob.2
  have hd0 : γ' 1 + γ' 3 = 1 / 2 := by
    have h0 := congr_fun hγ'_eq 0
    simp [mulVec, dotProduct, Fin.sum_univ_four] at h0
    linarith
  have hd1 : γ' 2 + γ' 3 = 1 / 2 := by
    have h1 := congr_fun hγ'_eq 1
    simp [mulVec, dotProduct, Fin.sum_univ_four] at h1
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_four, Pi.sub_apply]
  have h_star : γStar 0 = 1 / 2 ∧ γStar 1 = 0 ∧ γStar 2 = 0 ∧ γStar 3 = 1 / 2 := by
    simp [γStar]
  rcases h_star with ⟨hs0, hs1, hs2, hs3⟩
  change (1 - γStar 0) ^ 2 + (0 - γStar 1) ^ 2 + (0 - γStar 2) ^ 2 + (0 - γStar 3) ^ 2 ≤
    (1 - γ' 0) ^ 2 + (0 - γ' 1) ^ 2 + (0 - γ' 2) ^ 2 + (0 - γ' 3) ^ 2
  rw [hs0, hs1, hs2, hs3]
  have hg0 : γ' 0 = γ' 3 := by linarith
  have hg1 : γ' 1 = 1 / 2 - γ' 3 := by linarith
  have hg2 : γ' 2 = 1 / 2 - γ' 3 := by linarith
  rw [hg0, hg1, hg2]
  nlinarith [sq_nonneg (2 * γ' 3 - 1)]

end SquarePolytopeWitness

end Papers.arxiv_2203_05993
