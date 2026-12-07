module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BetaSubgaussian
public import PaperLib.Statistics.HighDimensional.SparsePacking
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import Papers.arxiv_2208_06326.Algorithms

import Mathlib.Data.Finset.Powerset
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Sparse Operator Norms, Covering Nets, Spherical Symmetry, and SVD Perturbation

This module establishes the deterministic and probabilistic ancillary results in Sections 5–6 of
Gao and Wang (`arXiv:2208.06326v2`): `k`-sparse bilinear and Euclidean operator-norm inequalities,
volumetric `ε`-nets of the `k`-sparse unit ball `B_0(k)`, `ℓ_∞` coordinate tail bounds on the
uniform sphere and for orthogonally invariant random vectors, CUSUM signal-profile maximization and
linear slope bounds, and soft-thresholded rank-1 SVD perturbation and support localization.

## Main declarations

* `Papers.arxiv_2208_06326.exists_symmetric_kOpNorm_part1_counterexample`,
  `Papers.arxiv_2208_06326.sup_sparseUnitBall_bilinear_le_abs_quad`,
  `Papers.arxiv_2208_06326.iSup_sparseUnitBall_bilinear_le`,
  `Papers.arxiv_2208_06326.iSup_sparseUnitBall_signed_bilinear_le`,
  `Papers.arxiv_2208_06326.norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall_left`,
  `Papers.arxiv_2208_06326.norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall`,
  `Papers.arxiv_2208_06326.iSup_norm_toEuclideanLin_sparseUnitBall_le`: `k`-sparse operator-norm
  comparisons and symmetric counterexample (`Lem:kOpNorm`).
* `Papers.arxiv_2208_06326.lem_sphere_linf_tail`,
  `Papers.arxiv_2208_06326.measureReal_linf_gt_of_ortho_invariant`: spherical `ℓ_∞` tail bound
  and Fubini transfer to `O(d)`-invariant random vectors (`Lem:Sphere`).
* `Papers.arxiv_2208_06326.exists_sparseUnitBall_net`: volumetric `ε`-net of `B_0(k)` of size at
  most `((1 + 2 / ε) e p / k)^k` and bilinear supremum discretization (`Lem:Net`).
* `Papers.arxiv_2208_06326.cusumFactor_at_changepoint`,
  `Papers.arxiv_2208_06326.cusumFactor_sub_ge`,
  `Papers.arxiv_2208_06326.cusumFactor_le_at_changepoint`: CUSUM signal-profile peak value,
  global linear slope lower bound, and maximization at `t = z` (`Eq:gamma_t`, `Eq:Thm11tmp2`).
* `Papers.arxiv_2208_06326.softThresholdMatrix_apply_eq_zero_of_notMem_l0Support`,
  `Papers.arxiv_2208_06326.l0Support_subset_of_isLeadingLeftSingularVec_softThresholdMatrix`,
  `Papers.arxiv_2208_06326.l0Norm_and_l1_le_of_isLeadingLeftSingularVec_softThresholdMatrix`,
  `Papers.arxiv_2208_06326.sum_sq_softThresholdMatrix_sub_le`,
  `Papers.arxiv_2208_06326.spectralNorm_softThresholdMatrix_sub_le`,
  `Papers.arxiv_2208_06326.norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg`,
  `Papers.arxiv_2208_06326.min_norm_sub_add_le_two_mul_sinAngle`,
  `Papers.arxiv_2208_06326.sinAngle_le_of_softThresholdMatrix`: soft-thresholded rank-1 matrix
  perturbation, support containment, and Wedin `sin ∠` bound (`Prop:ProjAngle`, `Eq:Thm11tmp1.5a`).

## Source correspondence

* `cpreg.tex`:
  * Lines 412–421, lines 1078–1083:
    `cusumFactor_at_changepoint`, `cusumFactor_sub_ge`, `cusumFactor_le_at_changepoint`.
  * Lines 1039–1059: `sum_sq_softThresholdMatrix_sub_le`,
    `spectralNorm_softThresholdMatrix_sub_le`, `sinAngle_le_of_softThresholdMatrix`,
    `l0Norm_and_l1_le_of_isLeadingLeftSingularVec_softThresholdMatrix`.
  * Lines 1189–1210: `exists_symmetric_kOpNorm_part1_counterexample`,
    `sup_sparseUnitBall_bilinear_le_abs_quad`, `iSup_sparseUnitBall_bilinear_le`,
    `norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall`.
  * Lines 1391–1409: `lem_sphere_linf_tail`,
    `measureReal_linf_gt_of_ortho_invariant`.
  * Lines 1412–1427: `exists_sparseUnitBall_net`.

## Formalization Notes

* In `cpreg.tex:1193` (`\label{Lem:kOpNorm}`, part 1, `arXiv:2208.06326v2`), the right-hand side is
  written without absolute values as `sup_{v ∈ B_0(2k)} v^\top A v`. For `A = -I_3` with `p = 3`,
  `k = 1`, the left-hand side equals `1` (`u = e_1`, `v = -e_1`) whereas
  `sup_{v ∈ B_0(2)} v^\top A v = 0` (`exists_symmetric_kOpNorm_part1_counterexample`). Placing
  `|w^\top A w|` on the right-hand side matches the Rayleigh-quotient proof on line 1200
  (`sup_sparseUnitBall_bilinear_le_abs_quad`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Private Subspace, Spectral, and Supremum Helpers -/

private def embedSparse {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ ∑ i : Fin m, if S.orderEmbOfFin hS i = j then w i else 0

private def extractSparse {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ u (S.orderEmbOfFin hS i)

private theorem embedSparse_apply_orderEmb {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    embedSparse hS w (S.orderEmbOfFin hS i) = w i := by
  simp [embedSparse]

private theorem embedSparse_apply_of_notMem {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w : EuclideanSpace ℝ (Fin m)) {j : Fin p} (hj : j ∉ S) :
    embedSparse hS w j = 0 := by
  change (∑ i : Fin m, if S.orderEmbOfFin hS i = j then w i else 0) = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : S.orderEmbOfFin hS i ≠ j := fun h ↦ hj (h ▸ Finset.orderEmbOfFin_mem S hS i)
  simp [hne]

private theorem embedSparse_sub {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w₁ w₂ : EuclideanSpace ℝ (Fin m)) :
    embedSparse hS (w₁ - w₂) = embedSparse hS w₁ - embedSparse hS w₂ := by
  ext j
  change (∑ i : Fin m, if S.orderEmbOfFin hS i = j then w₁ i - w₂ i else 0) =
    (∑ i : Fin m, if S.orderEmbOfFin hS i = j then w₁ i else 0) -
      ∑ i : Fin m, if S.orderEmbOfFin hS i = j then w₂ i else 0
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : S.orderEmbOfFin hS i = j <;> simp [h]

private theorem inner_embedSparse_left {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪embedSparse hS w, y⟫_ℝ = ⟪w, extractSparse hS y⟫_ℝ := by
  simp only [embedSparse, extractSparse, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ j : Fin p, y j * ∑ i : Fin m, (if S.orderEmbOfFin hS i = j then w i else 0)
      = ∑ j : Fin p, ∑ i : Fin m, (if S.orderEmbOfFin hS i = j then y j * w i else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : S.orderEmbOfFin hS i = j <;> simp [h]
    _ = ∑ i : Fin m, ∑ j : Fin p, (if S.orderEmbOfFin hS i = j then y j * w i else 0) :=
        Finset.sum_comm
    _ = ∑ i : Fin m, y (S.orderEmbOfFin hS i) * w i := by simp

private theorem norm_embedSparse {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w : EuclideanSpace ℝ (Fin m)) : ‖embedSparse hS w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_embedSparse_left, ← real_inner_self_eq_norm_sq]
  congr 1; ext i; exact embedSparse_apply_orderEmb hS w i

private theorem l0Norm_embedSparse_le {p m : ℕ} {S : Finset (Fin p)} (hS : S.card = m)
    (w : EuclideanSpace ℝ (Fin m)) : l0Norm (embedSparse hS w) ≤ m := by
  rw [l0Norm_def]
  refine (Finset.card_le_card (t := S) fun j hj ↦ ?_).trans hS.le
  by_contra hnot
  exact mem_l0Support_iff.mp hj (embedSparse_apply_of_notMem hS w hnot)

private theorem embedSparse_extractSparse_of_subset {p m : ℕ} {S : Finset (Fin p)}
    (hS : S.card = m) {u : EuclideanSpace ℝ (Fin p)} (hu : l0Support u ⊆ S) :
    embedSparse hS (extractSparse hS u) = u := by
  ext j
  by_cases hj : j ∈ S
  · have hrange : j ∈ Set.range (S.orderEmbOfFin hS) := by rwa [Finset.range_orderEmbOfFin S hS]
    obtain ⟨i, rfl⟩ := hrange
    exact embedSparse_apply_orderEmb hS (extractSparse hS u) i
  · rw [embedSparse_apply_of_notMem hS _ hj]
    symm; by_contra hne
    exact hj (hu (mem_l0Support_iff.mpr hne))

private theorem inner_toEuclideanLin_transpose_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem mul_transpose_toEuclideanLin_of_isLeading {p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix (Fin p) ι ℝ} {v : EuclideanSpace ℝ (Fin p)}
    (hv : IsLeadingLeftSingularVec M v) :
    (M * Mᵀ).toEuclideanLin v = (Matrix.spectralNorm M) ^ 2 • v := by
  obtain ⟨hv_norm, hv_op⟩ := isLeadingLeftSingularVec_iff.mp hv
  let σ := Matrix.spectralNorm M
  let z := (M * Mᵀ).toEuclideanLin v
  have hinner : ⟪z, v⟫_ℝ = σ ^ 2 := by
    dsimp only [z]
    rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_transpose_eq, real_inner_self_eq_norm_sq,
      hv_op]
  have hz_norm : ‖z‖ ≤ σ ^ 2 := by
    have h := Matrix.norm_toEuclideanLin_le_spectralNorm (M * Mᵀ) v
    rwa [Matrix.spectralNorm_mul_transpose_self, hv_norm, mul_one] at h
  have hdiff : ‖z - σ ^ 2 • v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_sq, hv_norm, mul_one,
      real_inner_smul_right, hinner]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz_norm 2]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _))))

private theorem bddAbove_ciSup_of_le {α : Type*} {s : Set α} {f : α → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) :
    BddAbove (Set.range fun x ↦ ⨆ (_ : x ∈ s), f x) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ s
  · have : Nonempty (x ∈ s) := ⟨hx⟩
    exact (ciSup_const (ι := x ∈ s)).le.trans (hf x hx)
  · have : IsEmpty (x ∈ s) := ⟨hx⟩
    exact (Real.iSup_of_isEmpty (f := fun _ : x ∈ s ↦ f x)).le.trans hB0

private theorem ciSup_mem_le_of_le {α : Type*} [Nonempty α] {s : Set α} {f : α → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) : (⨆ x ∈ s, f x) ≤ B := by
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x ∈ s
  · have : Nonempty (x ∈ s) := ⟨hx⟩
    exact (ciSup_const (ι := x ∈ s)).le.trans (hf x hx)
  · have : IsEmpty (x ∈ s) := ⟨hx⟩
    exact (Real.iSup_of_isEmpty (f := fun _ : x ∈ s ↦ f x)).le.trans hB0

private theorem le_ciSup_mem_of_mem {α : Type*} {s : Set α} {f : α → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) {x₀ : α} (hx₀ : x₀ ∈ s) :
    f x₀ ≤ ⨆ x ∈ s, f x := by
  have : Nonempty (x₀ ∈ s) := ⟨hx₀⟩
  exact (ciSup_const (ι := x₀ ∈ s)).symm.le.trans (le_ciSup (bddAbove_ciSup_of_le hB0 hf) x₀)

private theorem abs_inner_sparseUnitBall_le {p k : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ sparseUnitBall p k)
    (v : EuclideanSpace ℝ (Fin p)) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ Matrix.spectralNorm A * ‖v‖ := by
  calc |⟪u, A.toEuclideanLin v⟫_ℝ|
      ≤ ‖u‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (Matrix.spectralNorm A * ‖v‖) := by
        gcongr
        · exact (mem_sparseUnitBall_iff.mp hu).1
        · exact Matrix.norm_toEuclideanLin_le_spectralNorm A v
    _ = Matrix.spectralNorm A * ‖v‖ := one_mul _

/-! ### 2. Sparse Operator-Norm Comparisons and Counterexample (Lemma 6) -/

/-- Counterexample at `p = 3`, `k = 1`, `A = -I_3` showing that the unsigned right-hand side
`sup_{v ∈ B_0(2k)} v^\top A v` in the first part of the sparse operator-norm lemma evaluates to `0`
while `sup_{u, v ∈ B_0(k)} u^\top A v` equals `1`. -/
theorem exists_symmetric_kOpNorm_part1_counterexample :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A = -1 ∧ Aᵀ = A ∧
      (⨆ u ∈ sparseUnitBall 3 1, ⨆ v ∈ sparseUnitBall 3 1, ⟪u, A.toEuclideanLin v⟫_ℝ) = 1 ∧
      (⨆ v ∈ sparseUnitBall 3 2, ⟪v, A.toEuclideanLin v⟫_ℝ) = 0 ∧
      ¬ ((⨆ u ∈ sparseUnitBall 3 1, ⨆ v ∈ sparseUnitBall 3 1, ⟪u, A.toEuclideanLin v⟫_ℝ) ≤
        ⨆ v ∈ sparseUnitBall 3 2, ⟪v, A.toEuclideanLin v⟫_ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := -1
  have hA_apply : ∀ v : EuclideanSpace ℝ (Fin 3), A.toEuclideanLin v = -v := fun v ↦ by
    ext i; simp [A]
  have hquad_ub : ∀ v ∈ sparseUnitBall 3 2, ⟪v, A.toEuclideanLin v⟫_ℝ ≤ 0 := fun v _ ↦ by
    rw [hA_apply, inner_neg_right, real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖v‖]
  have hquad : (⨆ v ∈ sparseUnitBall 3 2, ⟪v, A.toEuclideanLin v⟫_ℝ) = 0 := by
    refine le_antisymm (ciSup_mem_le_of_le le_rfl hquad_ub) ?_
    have h0 := le_ciSup_mem_of_mem (f := fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) le_rfl hquad_ub
      (zero_mem_sparseUnitBall 3 2)
    rwa [inner_zero_left] at h0
  have hrow_ub : ∀ u ∈ sparseUnitBall 3 1, ∀ v ∈ sparseUnitBall 3 1,
      ⟪u, A.toEuclideanLin v⟫_ℝ ≤ 1 := fun u hu v hv ↦ by
    rw [hA_apply, inner_neg_right]
    have habs := abs_real_inner_le_norm u v
    have h1 : ‖u‖ * ‖v‖ ≤ 1 := by
      nlinarith [norm_nonneg u, norm_nonneg v, (mem_sparseUnitBall_iff.mp hu).1,
        (mem_sparseUnitBall_iff.mp hv).1]
    linarith [(neg_le_abs _).trans habs]
  have hinner_ub : ∀ u ∈ sparseUnitBall 3 1,
      (⨆ v ∈ sparseUnitBall 3 1, ⟪u, A.toEuclideanLin v⟫_ℝ) ≤ 1 := fun u hu ↦
    ciSup_mem_le_of_le zero_le_one (hrow_ub u hu)
  have hbilin :
      (⨆ u ∈ sparseUnitBall 3 1, ⨆ v ∈ sparseUnitBall 3 1, ⟪u, A.toEuclideanLin v⟫_ℝ) = 1 := by
    refine le_antisymm (ciSup_mem_le_of_le zero_le_one hinner_ub) ?_
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀ : e₀ ∈ sparseUnitBall 3 1 := by
      rw [mem_sparseUnitBall_iff, l0Norm_def]
      refine ⟨by simp [e₀], (Finset.card_le_card (t := {0}) fun j hj ↦ ?_).trans (by simp)⟩
      rw [mem_l0Support_iff] at hj
      by_contra hne
      rw [Finset.mem_singleton] at hne
      exact hj (by simp [e₀, hne])
    have hval : ⟪e₀, A.toEuclideanLin (-e₀)⟫_ℝ = 1 := by
      rw [hA_apply, neg_neg, real_inner_self_eq_norm_sq]; simp [e₀]
    have hstep1 : 1 ≤ ⨆ v ∈ sparseUnitBall 3 1, ⟪e₀, A.toEuclideanLin v⟫_ℝ := by
      rw [← hval]
      exact le_ciSup_mem_of_mem (f := fun v ↦ ⟪e₀, A.toEuclideanLin v⟫_ℝ) zero_le_one
        (hrow_ub e₀ he₀) (neg_mem_sparseUnitBall he₀)
    exact hstep1.trans (le_ciSup_mem_of_mem
      (f := fun u ↦ ⨆ v ∈ sparseUnitBall 3 1, ⟪u, A.toEuclideanLin v⟫_ℝ)
      zero_le_one hinner_ub he₀)
  exact ⟨A, rfl, by simp [A], hbilin, hquad, by rw [hbilin, hquad]; norm_num⟩

/-- Sharp symmetric `k`-sparse bilinear-to-quadratic reduction: for any symmetric matrix
`A ∈ ℝ^{p × p}` and `u, v ∈ B_0(k)`, `|u^\top A v| ≤ sup_{w ∈ B_0(2k)} |w^\top A w|`. -/
theorem sup_sparseUnitBall_bilinear_le_abs_quad {p k : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : Aᵀ = A) {u v : EuclideanSpace ℝ (Fin p)}
    (hu : u ∈ sparseUnitBall p k) (hv : v ∈ sparseUnitBall p k) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤
      ⨆ w ∈ sparseUnitBall p (2 * k), |⟪w, A.toEuclideanLin w⟫_ℝ| := by
  obtain ⟨hu_norm, hu_l0⟩ := mem_sparseUnitBall_iff.mp hu
  obtain ⟨hv_norm, hv_l0⟩ := mem_sparseUnitBall_iff.mp hv
  let S : Finset (Fin p) := l0Support u ∪ l0Support v
  let m : ℕ := S.card
  have hm_le : m ≤ 2 * k := by
    rw [l0Norm_def] at hu_l0 hv_l0
    exact (Finset.card_union_le _ _).trans ((add_le_add hu_l0 hv_l0).trans_eq (two_mul k).symm)
  have hSm : S.card = m := rfl
  let e := S.orderEmbOfFin hSm
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i₁ i₂ ↦ A (e i₁) (e i₂)
  have hB_sym : Bᵀ = B := by
    ext i₁ i₂; exact congrFun (congrFun hA (e i₁)) (e i₂)
  have hbilin_eq : ∀ x y : EuclideanSpace ℝ (Fin m),
      ⟪embedSparse hSm x, A.toEuclideanLin (embedSparse hSm y)⟫_ℝ =
        ⟪x, B.toEuclideanLin y⟫_ℝ := fun x y ↦ by
    rw [inner_embedSparse_left]
    congr 1; ext i₁
    change ∑ j : Fin p, A (e i₁) j * (∑ i₂ : Fin m, if e i₂ = j then y i₂ else 0) =
      ∑ i₂ : Fin m, A (e i₁) (e i₂) * y i₂
    calc ∑ j : Fin p, A (e i₁) j * (∑ i₂ : Fin m, if e i₂ = j then y i₂ else 0)
        = ∑ j : Fin p, ∑ i₂ : Fin m, (if e i₂ = j then A (e i₁) j * y i₂ else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            by_cases h : e i₂ = j <;> simp [h]
      _ = ∑ i₂ : Fin m, ∑ j : Fin p, (if e i₂ = j then A (e i₁) j * y i₂ else 0) :=
          Finset.sum_comm
      _ = ∑ i₂ : Fin m, A (e i₁) (e i₂) * y i₂ := by simp
  let u' := extractSparse hSm u
  let v' := extractSparse hSm v
  have hu_eq : embedSparse hSm u' = u :=
    embedSparse_extractSparse_of_subset hSm Finset.subset_union_left
  have hv_eq : embedSparse hSm v' = v :=
    embedSparse_extractSparse_of_subset hSm Finset.subset_union_right
  have hu'_norm : ‖u'‖ ≤ 1 := by rw [← norm_embedSparse hSm u', hu_eq]; exact hu_norm
  have hv'_norm : ‖v'‖ ≤ 1 := by rw [← norm_embedSparse hSm v', hv_eq]; exact hv_norm
  have hquad_ub : ∀ w ∈ sparseUnitBall p (2 * k),
      |⟪w, A.toEuclideanLin w⟫_ℝ| ≤ Matrix.spectralNorm A := fun w hw ↦
    (abs_inner_sparseUnitBall_le A hw w).trans
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg A) (mem_sparseUnitBall_iff.mp hw).1)
  have hlhs_le : |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ Matrix.spectralNorm B := by
    rw [← hu_eq, ← hv_eq, hbilin_eq]
    calc |⟪u', B.toEuclideanLin v'⟫_ℝ|
        ≤ ‖u'‖ * ‖B.toEuclideanLin v'‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * Matrix.spectralNorm B := by
          gcongr
          exact (Matrix.norm_toEuclideanLin_le_spectralNorm B v').trans
            (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg B) hv'_norm)
      _ = Matrix.spectralNorm B := one_mul _
  let σ := Matrix.spectralNorm B
  rcases eq_or_lt_of_le (Matrix.spectralNorm_nonneg B) with hσ0 | hσ_pos
  · refine (hlhs_le.trans_eq hσ0.symm).trans ?_
    have hz0 := le_ciSup_mem_of_mem (f := fun w ↦ |⟪w, A.toEuclideanLin w⟫_ℝ|)
      (Matrix.spectralNorm_nonneg A) hquad_ub (zero_mem_sparseUnitBall p (2 * k))
    rwa [inner_zero_left, abs_zero] at hz0
  · have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hB0 : B = 0 := by
        ext i₁ i₂
        exact Fin.elim0 ⟨i₁.1, by omega⟩
      simp [hB0] at hσ_pos
    let w₀ := canonicalLeadingLeftSingularVec B
    have hw₀ : IsLeadingLeftSingularVec B w₀ :=
      isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec hm_pos B
    obtain ⟨hw₀_norm, _⟩ := isLeadingLeftSingularVec_iff.mp hw₀
    have hBB : (B * B).toEuclideanLin w₀ = σ ^ 2 • w₀ := by
      simpa [hB_sym] using mul_transpose_toEuclideanLin_of_isLeading hw₀
    let wPos := B.toEuclideanLin w₀ + σ • w₀
    have hex_z : ∃ z : EuclideanSpace ℝ (Fin m),
        ‖z‖ = 1 ∧ |⟪z, B.toEuclideanLin z⟫_ℝ| = σ := by
      by_cases hwPos : wPos = 0
      · refine ⟨w₀, hw₀_norm, ?_⟩
        have hBw₀ : B.toEuclideanLin w₀ = -(σ • w₀) := eq_neg_iff_add_eq_zero.mpr hwPos
        rw [hBw₀, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw₀_norm,
          one_pow, mul_one, abs_neg, abs_of_pos hσ_pos]
      · let z := ‖wPos‖⁻¹ • wPos
        have hnorm_pos : 0 < ‖wPos‖ := norm_pos_iff.mpr hwPos
        have hz_norm : ‖z‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hBwPos : B.toEuclideanLin wPos = σ • wPos := by
          dsimp only [wPos]
          rw [map_add, map_smul, ← mul_toEuclideanLin_apply, hBB, smul_add, add_comm]
          congr 1; rw [smul_smul, sq]
        refine ⟨z, hz_norm, ?_⟩
        dsimp only [z]
        rw [map_smul, hBwPos, smul_comm, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hz_norm, one_pow, mul_one, abs_of_pos hσ_pos]
    obtain ⟨z, hz_norm, hz_val⟩ := hex_z
    let w := embedSparse hSm z
    have hw_mem : w ∈ sparseUnitBall p (2 * k) :=
      mem_sparseUnitBall_iff.mpr
        ⟨(norm_embedSparse hSm z).trans_le hz_norm.le, (l0Norm_embedSparse_le hSm z).trans hm_le⟩
    have hw_val : σ = |⟪w, A.toEuclideanLin w⟫_ℝ| := by
      dsimp only [w]; rw [hbilin_eq, hz_val]
    refine hlhs_le.trans ?_
    change σ ≤ _
    rw [hw_val]
    exact le_ciSup_mem_of_mem (f := fun w ↦ |⟪w, A.toEuclideanLin w⟫_ℝ|)
      (Matrix.spectralNorm_nonneg A) hquad_ub hw_mem

/-- Supremum form of the symmetric `k`-sparse bilinear-to-quadratic bound with absolute values. -/
theorem iSup_sparseUnitBall_bilinear_le {p k : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = A) :
    (⨆ u ∈ sparseUnitBall p k, ⨆ v ∈ sparseUnitBall p k, |⟪u, A.toEuclideanLin v⟫_ℝ|) ≤
      ⨆ w ∈ sparseUnitBall p (2 * k), |⟪w, A.toEuclideanLin w⟫_ℝ| := by
  have h0 : 0 ≤ ⨆ w ∈ sparseUnitBall p (2 * k), |⟪w, A.toEuclideanLin w⟫_ℝ| := by
    have hz := le_ciSup_mem_of_mem (f := fun w ↦ |⟪w, A.toEuclideanLin w⟫_ℝ|)
      (Matrix.spectralNorm_nonneg A)
      (fun w hw ↦ (abs_inner_sparseUnitBall_le A hw w).trans
        (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg A) (mem_sparseUnitBall_iff.mp hw).1))
      (zero_mem_sparseUnitBall p (2 * k))
    rwa [inner_zero_left, abs_zero] at hz
  refine ciSup_mem_le_of_le h0 fun u hu ↦ ciSup_mem_le_of_le h0 fun v hv ↦ ?_
  exact sup_sparseUnitBall_bilinear_le_abs_quad hA hu hv

/-- Signed-left-hand-side supremum form of the symmetric `k`-sparse bilinear-to-quadratic bound. -/
theorem iSup_sparseUnitBall_signed_bilinear_le {p k : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : Aᵀ = A) :
    (⨆ u ∈ sparseUnitBall p k, ⨆ v ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin v⟫_ℝ) ≤
      ⨆ w ∈ sparseUnitBall p (2 * k), |⟪w, A.toEuclideanLin w⟫_ℝ| := by
  have h0 : 0 ≤ ⨆ w ∈ sparseUnitBall p (2 * k), |⟪w, A.toEuclideanLin w⟫_ℝ| := by
    have hz := le_ciSup_mem_of_mem (f := fun w ↦ |⟪w, A.toEuclideanLin w⟫_ℝ|)
      (Matrix.spectralNorm_nonneg A)
      (fun w hw ↦ (abs_inner_sparseUnitBall_le A hw w).trans
        (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg A) (mem_sparseUnitBall_iff.mp hw).1))
      (zero_mem_sparseUnitBall p (2 * k))
    rwa [inner_zero_left, abs_zero] at hz
  refine ciSup_mem_le_of_le h0 fun u hu ↦ ciSup_mem_le_of_le h0 fun v hv ↦ ?_
  exact (le_abs_self _).trans (sup_sparseUnitBall_bilinear_le_abs_quad hA hu hv)

private theorem card_powersetCard_filter_mem {p k : ℕ} (hk1 : 1 ≤ k) (j : Fin p) :
    (((Finset.univ : Finset (Fin p)).powersetCard k).filter (fun S ↦ j ∈ S)).card =
      (p - 1).choose (k - 1) := by
  let T₀ := ((Finset.univ : Finset (Fin p)).erase j).powersetCard (k - 1)
  have hbij : (((Finset.univ : Finset (Fin p)).powersetCard k).filter (fun S ↦ j ∈ S)).card =
      T₀.card := by
    refine Finset.card_bij (fun S _ ↦ S.erase j) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      (fun T hT ↦ ?_)
    · obtain ⟨hSp, hjS⟩ := Finset.mem_filter.mp hS
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hjS, (Finset.mem_powersetCard.mp hSp).2]
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, rfl⟩
    · rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
    · obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hjT : j ∉ T := fun hj ↦ (Finset.mem_erase.mp (hTsub hj)).1 rfl
      refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_insert_of_notMem hjT, hTcard]
      exact ⟨⟨Finset.subset_univ _, by omega⟩, Finset.mem_insert_self j T⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

/-- Fixed-vector `k`-sparse subset-averaging bound: for any matrix `A ∈ ℝ^{p × p}`, `1 ≤ k ≤ p`,
and `v ∈ ℝ^p`, `‖A v‖_2 ≤ √(p / k) * sup_{u ∈ B_0(k)} u^\top A v`. -/
theorem norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall_left {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖A.toEuclideanLin v‖ ≤
      √((p : ℝ) / (k : ℝ)) * ⨆ u ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin v⟫_ℝ := by
  let y := A.toEuclideanLin v
  let ψ := ⨆ u ∈ sparseUnitBall p k, ⟪u, y⟫_ℝ
  have h_ub : ∀ u ∈ sparseUnitBall p k, ⟪u, y⟫_ℝ ≤ ‖y‖ := fun u hu ↦
    (le_abs_self _).trans ((abs_real_inner_le_norm u y).trans
      (mul_le_of_le_one_left (norm_nonneg y) (mem_sparseUnitBall_iff.mp hu).1))
  have hψ_nonneg : 0 ≤ ψ := by
    have h0 := le_ciSup_mem_of_mem (f := fun u ↦ ⟪u, y⟫_ℝ) (norm_nonneg y) h_ub
      (zero_mem_sparseUnitBall p k)
    rwa [inner_zero_left] at h0
  by_cases hy0 : y = 0
  · rw [show ‖A.toEuclideanLin v‖ = 0 by simp [y, hy0]]; positivity
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let vt : EuclideanSpace ℝ (Fin p) := ‖y‖⁻¹ • y
    have hvt_norm : ‖vt‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hvt_inner : ⟪vt, y⟫_ℝ = ‖y‖ := by
      dsimp only [vt]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hy_pos.ne', one_mul]
    let P := (Finset.univ : Finset (Fin p)).powersetCard k
    have hc1_pos_nat : 0 < (p - 1).choose (k - 1) := Nat.choose_pos (by omega)
    let c1 : ℝ := ((p - 1).choose (k - 1) : ℝ)
    let c0 : ℝ := (p.choose k : ℝ)
    have hc1_pos : 0 < c1 := Nat.cast_pos.mpr hc1_pos_nat
    have hratio : c0 / c1 = (p : ℝ) / (k : ℝ) := by
      have hnat : p.choose k * k = p * (p - 1).choose (k - 1) := by
        have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
        rw [show p - 1 + 1 = p by omega, show k - 1 + 1 = k by omega] at h; linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [div_eq_div_iff hc1_pos.ne' hk_pos.ne']
      dsimp only [c0, c1]; exact_mod_cast hnat
    have hboole : ∀ j : Fin p, (∑ S ∈ P, if j ∈ S then (1 : ℝ) else 0) = c1 := fun j ↦ by
      rw [Finset.sum_boole, card_powersetCard_filter_mem hk1 j]
    have hsum_inner : ∑ S ∈ P, ⟪restrictVec S vt, y⟫_ℝ = c1 * ‖y‖ := by
      have h1 : ∀ S : Finset (Fin p), ⟪restrictVec S vt, y⟫_ℝ =
          ∑ j : Fin p, (if j ∈ S then (1 : ℝ) else 0) * (vt j * y j) := fun S ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictVec_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj, mul_comm]
      simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hboole]; rw [← Finset.mul_sum]
      congr 1; rw [← hvt_inner]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hsum_norm_sq : ∑ S ∈ P, ‖restrictVec S vt‖ ^ 2 = c1 := by
      simp_rw [norm_sq_restrictVec]
      have h1 : ∀ S : Finset (Fin p), (∑ j ∈ S, (vt j) ^ 2) =
          ∑ j : Fin p, (if j ∈ S then (1 : ℝ) else 0) * (vt j) ^ 2 := fun S ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have ha : ∑ x ∈ Finset.univ.filter (· ∈ S),
            (if x ∈ S then (1 : ℝ) else 0) * (vt x) ^ 2 = ∑ j ∈ S, (vt j) ^ 2 := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
        have hb : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S),
            (if x ∈ S then (1 : ℝ) else 0) * (vt x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        linarith
      simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hboole]; rw [← Finset.mul_sum]
      have hsq1 : ∑ j : Fin p, (vt j) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq vt
        simp only [Real.norm_eq_abs, sq_abs, hvt_norm, one_pow] at this; exact this.symm
      rw [hsq1, mul_one]
    have hterm_le : ∀ S ∈ P, ⟪restrictVec S vt, y⟫_ℝ ≤ ‖restrictVec S vt‖ * ψ := fun S hS ↦ by
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let w := restrictVec S vt
      by_cases hw0 : w = 0
      · simp [w, hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let u := ‖w‖⁻¹ • w
        have hu_mem : u ∈ sparseUnitBall p k := mem_sparseUnitBall_iff.mpr ⟨by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne'],
          (l0Norm_smul_le _ w).trans ((l0Norm_restrictVec_le S vt).trans hScard.le)⟩
        have hu_le : ⟪u, y⟫_ℝ ≤ ψ :=
          le_ciSup_mem_of_mem (f := fun z ↦ ⟪z, y⟫_ℝ) (norm_nonneg y) h_ub hu_mem
        have hid : ⟪w, y⟫_ℝ = ‖w‖ * ⟪u, y⟫_ℝ := by
          dsimp only [u]
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
        rw [hid]; exact mul_le_mul_of_nonneg_left hu_le hw_pos.le
    have hcs : ∑ S ∈ P, ‖restrictVec S vt‖ ≤ √(c1 * c0) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun S _ ↦ norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun S ↦ ‖restrictVec S vt‖) (fun _ ↦ (1 : ℝ))
      have hP_card : (P.card : ℝ) = c0 := by simp [P, c0, Finset.card_powersetCard]
      simpa [hsum_norm_sq, hP_card] using h
    have hdiv : ‖y‖ ≤ (√(c1 * c0) / c1) * ψ := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hc1_pos]
      calc c1 * ‖y‖ = ∑ S ∈ P, ⟪restrictVec S vt, y⟫_ℝ := hsum_inner.symm
        _ ≤ ∑ S ∈ P, ‖restrictVec S vt‖ * ψ := Finset.sum_le_sum hterm_le
        _ = (∑ S ∈ P, ‖restrictVec S vt‖) * ψ := (Finset.sum_mul _ _ _).symm
        _ ≤ √(c1 * c0) * ψ := mul_le_mul_of_nonneg_right hcs hψ_nonneg
    have hsqrt_eq : √(c1 * c0) / c1 = √((p : ℝ) / (k : ℝ)) := by
      rw [← hratio, ← sq_eq_sq₀ (by positivity) (by positivity), div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    rwa [hsqrt_eq] at hdiv

/-- Second claim of the `k`-sparse operator-norm lemma: for any matrix `A ∈ ℝ^{p × p}`,
`1 ≤ k ≤ p`, and `v ∈ B_0(k)`, `‖A v‖_2 ≤ √(p / k) * sup_{u, w ∈ B_0(k)} u^\top A w`. -/
theorem norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ)
    {v : EuclideanSpace ℝ (Fin p)} (hv : v ∈ sparseUnitBall p k) :
    ‖A.toEuclideanLin v‖ ≤
      √((p : ℝ) / (k : ℝ)) *
        ⨆ u ∈ sparseUnitBall p k, ⨆ w ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin w⟫_ℝ := by
  refine (norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall_left hk1 hkp A v).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h_inner_ub : ∀ u ∈ sparseUnitBall p k,
      (⨆ w ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin w⟫_ℝ) ≤ Matrix.spectralNorm A := fun u hu ↦
    ciSup_mem_le_of_le (Matrix.spectralNorm_nonneg A) fun w hw ↦
      (le_abs_self _).trans ((abs_inner_sparseUnitBall_le A hu w).trans
        (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg A) (mem_sparseUnitBall_iff.mp hw).1))
  have h0 : 0 ≤ ⨆ u ∈ sparseUnitBall p k, ⨆ w ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin w⟫_ℝ := by
    have hz1 := le_ciSup_mem_of_mem
      (f := fun w ↦ ⟪(0 : EuclideanSpace ℝ (Fin p)), A.toEuclideanLin w⟫_ℝ)
      (Matrix.spectralNorm_nonneg A) (fun _ _ ↦ by simp [Matrix.spectralNorm_nonneg A])
      (zero_mem_sparseUnitBall p k)
    rw [inner_zero_left] at hz1
    exact hz1.trans (le_ciSup_mem_of_mem
      (f := fun u ↦ ⨆ w ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin w⟫_ℝ)
      (Matrix.spectralNorm_nonneg A) h_inner_ub (zero_mem_sparseUnitBall p k))
  refine ciSup_mem_le_of_le h0 fun u hu ↦ ?_
  exact (le_ciSup_mem_of_mem (f := fun w ↦ ⟪u, A.toEuclideanLin w⟫_ℝ)
    (Matrix.spectralNorm_nonneg A)
    (fun w hw ↦ (le_abs_self _).trans ((abs_inner_sparseUnitBall_le A hu w).trans
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg A) (mem_sparseUnitBall_iff.mp hw).1)))
    hv).trans (le_ciSup_mem_of_mem
      (f := fun u' ↦ ⨆ w ∈ sparseUnitBall p k, ⟪u', A.toEuclideanLin w⟫_ℝ)
      (Matrix.spectralNorm_nonneg A) h_inner_ub hu)

/-- Supremum form of the second claim of the `k`-sparse operator-norm lemma over `v ∈ B_0(k)`. -/
theorem iSup_norm_toEuclideanLin_sparseUnitBall_le {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    (⨆ v ∈ sparseUnitBall p k, ‖A.toEuclideanLin v‖) ≤
      √((p : ℝ) / (k : ℝ)) *
        ⨆ u ∈ sparseUnitBall p k, ⨆ w ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin w⟫_ℝ :=
  ciSup_mem_le_of_le ((norm_nonneg _).trans
    (norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall hk1 hkp A
      (zero_mem_sparseUnitBall p k)))
    fun _ hv ↦ norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall hk1 hkp A hv

/-! ### 3. Spherical Maximum-Coordinate Tail and Orthogonal Invariance (Lemma 11) -/

/-- Maximum-coordinate (`ℓ_∞`) tail bound for a random vector uniformly distributed on the unit
sphere `S^{p - 1}` when `δ ≥ exp (-p / 16)`. -/
theorem lem_sphere_linf_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    (hp : 1 ≤ p) {X : Ω → sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hX : HasLaw X (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) μ)
    {δ : ℝ} (hδ : Real.exp (-(p : ℝ) / 16) ≤ δ) :
    μ.real {ω | ∃ i : Fin p, √(4 * Real.log (2 / δ) / (p : ℝ)) < |(X ω).1 i|} ≤
      (p : ℝ) * δ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using (by omega : 0 < p))
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hδ_pos : 0 < δ := (Real.exp_pos _).trans_le hδ
  by_cases hδ2 : 2 < δ
  · calc
      μ.real {ω | ∃ i : Fin p, √(4 * Real.log (2 / δ) / (p : ℝ)) < |(X ω).1 i|}
        ≤ μ.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ (p : ℝ) * δ := by nlinarith
  · push Not at hδ2
    let ε : ℝ := √(4 * Real.log (2 / δ) / (p : ℝ))
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ2)
    have harg_nn : 0 ≤ 4 * Real.log (2 / δ) / (p : ℝ) := by positivity
    have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
    have hε_sq : ε ^ 2 = 4 * Real.log (2 / δ) / (p : ℝ) := Real.sq_sqrt harg_nn
    have hvec := hX.isSubgaussianVec_uniformSphereMeasure_fin
    have hcoord_le : ∀ i : Fin p, μ.real {ω | ε ≤ |(X ω).1 i|} ≤ δ := fun i ↦ by
      let v : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i (1 : ℝ)
      have hv : ‖v‖ ≤ 1 := by simp [v]
      have hsub_in := hvec.hasSubgaussianMGF_inner_of_norm_le_one hv
      have hfun : (fun ω ↦ ⟪v, ((X ω : sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
          EuclideanSpace ℝ (Fin p))⟫_ℝ) = fun ω ↦ (X ω).1 i := by
        ext ω; simp [v, EuclideanSpace.inner_single_left]
      have hsub : HasSubgaussianMGF (fun ω ↦ (X ω).1 i) _ μ := hfun ▸ hsub_in
      have hexp : -ε ^ 2 / (2 * (1 / (p : ℝ))) = -2 * Real.log (2 / δ) := by
        rw [hε_sq]; field_simp [hp_pos.ne']; ring
      have h1 : μ.real {ω | ε ≤ (X ω).1 i} ≤ Real.exp (-2 * Real.log (2 / δ)) :=
        (hsub.measure_ge_le hε_nn).trans_eq (by
          change Real.exp (-ε ^ 2 / (2 * (1 / (p : ℝ)))) = _; rw [hexp])
      have h2 : μ.real {ω | ε ≤ -((X ω).1 i)} ≤ Real.exp (-2 * Real.log (2 / δ)) :=
        (hsub.neg.measure_ge_le hε_nn).trans_eq (by
          change Real.exp (-ε ^ 2 / (2 * (1 / (p : ℝ)))) = _; rw [hexp])
      have hsub_u : {ω | ε ≤ |(X ω).1 i|} ⊆ {ω | ε ≤ (X ω).1 i} ∪ {ω | ε ≤ -((X ω).1 i)} :=
        fun _ hω ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢; exact le_abs.mp hω
      have hle_exp : 2 * Real.exp (-2 * Real.log (2 / δ)) ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
        gcongr; linarith
      have hrhs : 2 * Real.exp (-Real.log (2 / δ)) = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ_pos), inv_div]; ring
      refine (measureReal_mono hsub_u).trans ((measureReal_union_le _ _).trans ?_)
      change μ.real {ω | ε ≤ (X ω).1 i} + μ.real {ω | ε ≤ -(X ω).1 i} ≤ δ
      linarith [h1, h2]
    have hsub_union : {ω | ∃ i : Fin p, ε < |(X ω).1 i|} ⊆ ⋃ i : Fin p, {ω | ε ≤ |(X ω).1 i|} :=
      fun ω ⟨i, hi⟩ ↦ mem_iUnion.mpr ⟨i, hi.le⟩
    calc
      μ.real {ω | ∃ i : Fin p, ε < |(X ω).1 i|}
        ≤ μ.real (⋃ i : Fin p, {ω | ε ≤ |(X ω).1 i|}) := measureReal_mono hsub_union
      _ ≤ ∑ i : Fin p, μ.real {ω | ε ≤ |(X ω).1 i|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin p, δ := Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = (p : ℝ) * δ := by simp

private theorem norm_orthogonalGroup_toEuclideanLin {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖U.1.toEuclideanLin x‖ = ‖x‖ := by
  have hcol : U.1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  exact hcol.norm_toEuclideanLin x

private theorem hasLaw_haarProb_orbit_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    HasLaw
      (fun H : Matrix.orthogonalGroup (Fin d) ℝ ↦
        (⟨H.1.toEuclideanLin u.1, by
          rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_toEuclideanLin]
          exact mem_sphere_zero_iff_norm.mp u.2⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin d) ℝ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  subst hm
  let G := Matrix.orthogonalGroup (Fin (m + 1)) ℝ
  let μH : Measure G := TauCeti.haarProb G
  let orb : G → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun H ↦
    ⟨H.1.toEuclideanLin u.1, by
      rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_toEuclideanLin]
      exact mem_sphere_zero_iff_norm.mp u.2⟩
  have horb_cont : Continuous orb := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)) _
  refine ⟨horb_cont.measurable.aemeasurable, ?_⟩
  let μO := TauCeti.orthogonalGroupMeasure (m + 1)
  have hμO_ne0 : μO univ ≠ 0 := fun h0 ↦ (TauCeti.orthogonalGroupVolume_pos (m + 1)).ne'
    (by rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero])
  have hμO_top : μO univ ≠ ⊤ := measure_ne_top μO univ
  let ν : Measure G := (μO univ)⁻¹ • μO
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμO_ne0 hμO_top]⟩
  have hν_haar : ν.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul μO (ENNReal.inv_ne_zero.mpr hμO_top)
      (ENNReal.inv_ne_top.mpr hμO_ne0)
  have hμH_eq : μH = ν := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μH ν
  have hlast_meas : Measurable (TauCeti.orthogonalGroupLastColumn m) :=
    (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
  have hlast_map : μH.map (TauCeti.orthogonalGroupLastColumn m) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
    have hmap_ν : ν.map (TauCeti.orthogonalGroupLastColumn m) =
        ((μO univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ) • σ := by
      ext s hs
      rw [Measure.map_apply hlast_meas hs, _root_.smul_apply, ← Measure.map_apply hlast_meas hs,
        TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    have h1 : ((μO univ)⁻¹ * TauCeti.orthogonalGroupMeasure m univ) * σ univ = 1 := by
      have hu : (ν.map (TauCeti.orthogonalGroupLastColumn m)) univ = 1 := by
        rw [Measure.map_apply hlast_meas MeasurableSet.univ, preimage_univ, measure_univ]
      rwa [hmap_ν, _root_.smul_apply, smul_eq_mul] at hu
    rw [hμH_eq, hmap_ν, ENNReal.eq_inv_of_mul_eq_one_left h1, ← uniformSphereMeasure_def]
  obtain ⟨g₀, hg₀⟩ := TauCeti.orthogonalGroupLastColumn_surjective m u
  have hcomp : orb = (TauCeti.orthogonalGroupLastColumn m) ∘ (· * g₀) := by
    ext H i
    have hu_eq : u.1 = g₀.1.toEuclideanLin (EuclideanSpace.single (Fin.last m) 1) := by
      ext j
      rw [← hg₀, TauCeti.coe_orthogonalGroupLastColumn,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rfl
    have hrhs : ((TauCeti.orthogonalGroupLastColumn m ∘ fun x ↦ x * g₀) H :
        EuclideanSpace ℝ (Fin (m + 1))) =
        (H * g₀).1.toEuclideanLin (EuclideanSpace.single (Fin.last m) 1) := by
      ext j
      rw [Function.comp_apply, TauCeti.coe_orthogonalGroupLastColumn,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rfl
    change (H.1.toEuclideanLin u.1) i =
      ((TauCeti.orthogonalGroupLastColumn m ∘ fun x ↦ x * g₀) H :
        EuclideanSpace ℝ (Fin (m + 1))) i
    rw [hrhs, hu_eq, Submonoid.coe_mul, mul_toEuclideanLin_apply]
  have hmul_meas : Measurable (· * g₀ : G → G) := (continuous_id.mul continuous_const).measurable
  change μH.map orb = _
  rw [hcomp, ← Measure.map_map hlast_meas hmul_meas, map_mul_right_eq_self μH g₀, hlast_map]

/-- Orthogonal-invariance `ℓ_∞` versus `ℓ_2` tail bound: if `V : Ω → ℝ^d` (`d ≥ 1`) is measurable
and `O(d)`-invariant in distribution under a probability measure `μ`, then for every
`δ ≥ exp (-d / 16)`, `μ.real {ω | ∃ i, √(4 log(2 / δ) / d) ‖V ω‖ < |V ω i|} ≤ d * δ`. -/
theorem measureReal_linf_gt_of_ortho_invariant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {V : Ω → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    (horth : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ,
      HasLaw (fun ω ↦ U.1.toEuclideanLin (V ω)) (μ.map V) μ)
    {δ : ℝ} (hδ : Real.exp (-(d : ℝ) / 16) ≤ δ) :
    μ.real {ω | ∃ i : Fin d, √(4 * Real.log (2 / δ) / (d : ℝ)) * ‖V ω‖ < |V ω i|} ≤
      (d : ℝ) * δ := by
  let c : ℝ := √(4 * Real.log (2 / δ) / (d : ℝ))
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∃ i : Fin d, c * ‖x‖ < |x i|}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋃ i : Fin d, {x | c * ‖x‖ < |x i|} by ext x; simp [B]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt
      (continuous_const.mul continuous_norm).measurable
      (continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).measurable
  let G := Matrix.orthogonalGroup (Fin d) ℝ
  let μH : Measure G := TauCeti.haarProb G
  let act : G × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1.1.toEuclideanLin p.2
  have hact_cont : Continuous act := (PiLp.continuous_toLp 2 _).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  let φ : Ω × G → EuclideanSpace ℝ (Fin d) := fun p ↦ act (p.2, V p.1)
  let E : Set (Ω × G) := φ ⁻¹' B
  have hE_meas : MeasurableSet E :=
    (hact_cont.measurable.comp (measurable_snd.prodMk (hV.comp measurable_fst))) hB_meas
  have hprod_symm : (μ.prod μH) E = μ (V ⁻¹' B) := by
    rw [Measure.prod_apply_symm hE_meas]
    have hslice : ∀ H : G, μ ((fun ω ↦ (ω, H)) ⁻¹' E) = μ (V ⁻¹' B) := fun H ↦ by
      have hU_meas : Measurable (fun ω : Ω ↦ H.1.toEuclideanLin (V ω)) :=
        (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp hV
      calc μ ((fun ω ↦ H.1.toEuclideanLin (V ω)) ⁻¹' B)
          = (μ.map (fun ω ↦ H.1.toEuclideanLin (V ω))) B := (Measure.map_apply hU_meas hB_meas).symm
        _ = (μ.map V) B := by rw [(horth H).map_eq]
        _ = μ (V ⁻¹' B) := Measure.map_apply hV hB_meas
    simp_rw [hslice]; simp [μH]
  have hslice_le : ∀ ω : Ω, μH (Prod.mk ω ⁻¹' E) ≤ ENNReal.ofReal ((d : ℝ) * δ) := fun ω ↦ by
    by_cases hv0 : V ω = 0
    · have hemp : Prod.mk ω ⁻¹' E = ∅ := by ext H; simp [E, φ, act, hv0, B]
      simp [hemp]
    · have hr_pos : 0 < ‖V ω‖ := norm_pos_iff.mpr hv0
      let u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨‖V ω‖⁻¹ • V ω, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
          inv_mul_cancel₀ hr_pos.ne']⟩
      let orb : G → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun H ↦ ⟨H.1.toEuclideanLin u.1, by
        rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_toEuclideanLin]
        exact mem_sphere_zero_iff_norm.mp u.2⟩
      have hset_eq : Prod.mk ω ⁻¹' E = {H : G | ∃ i : Fin d, c < |(orb H).1 i|} := by
        ext H
        have hHV : H.1.toEuclideanLin (V ω) = ‖V ω‖ • (orb H).1 := by
          dsimp only [orb, u]; rw [map_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        simp only [mem_preimage, E, φ, act, B, Set.mem_ofPred_eq, hHV, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp (orb H).2, mul_one, PiLp.smul_apply,
          smul_eq_mul, abs_mul]
        exact exists_congr fun _ ↦ by rw [mul_comm c ‖V ω‖, mul_lt_mul_iff_right₀ hr_pos]
      rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top μH _)]
      exact ENNReal.ofReal_le_ofReal
        (lem_sphere_linf_tail hd (hasLaw_haarProb_orbit_uniformSphereMeasure hd u) hδ)
  have hbound : μ (V ⁻¹' B) ≤ ENNReal.ofReal ((d : ℝ) * δ) := by
    rw [← hprod_symm, Measure.prod_apply hE_meas]
    exact (lintegral_mono hslice_le).trans (by simp)
  have hδ_pos : 0 < (d : ℝ) * δ := mul_pos (by exact_mod_cast hd) ((Real.exp_pos _).trans_le hδ)
  change (μ (V ⁻¹' B)).toReal ≤ (d : ℝ) * δ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal hδ_pos.le)

/-! ### 4. Sparse Unit-Ball Covering Net (Lemma 12) -/

/-- Volumetric `ε`-net of the `k`-sparse Euclidean unit ball `B_0(k)` (`1 ≤ k ≤ p`, `0 < ε < 1`)
with cardinality at most `((1 + 2 / ε) e p / k)^k`, `k`-sparse approximation error `≤ ε`, and
`(1 - ε)⁻¹` discretization of both signed and absolute bilinear suprema. -/
theorem exists_sparseUnitBall_net {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin p)),
      (↑N : Set (EuclideanSpace ℝ (Fin p))) ⊆ sparseUnitBall p k ∧
      (N.card : ℝ) ≤ ((1 + 2 / ε) * Real.exp 1 * (p : ℝ) / (k : ℝ)) ^ k ∧
      (∀ x ∈ sparseUnitBall p k, ∃ u ∈ N, ‖x - u‖ ≤ ε ∧ l0Norm (x - u) ≤ k) ∧
      (∀ (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)),
        (⨆ u ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin v⟫_ℝ) ≤
          (1 - ε)⁻¹ * ⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))),
            ⟪u, A.toEuclideanLin v⟫_ℝ) ∧
      (∀ (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)),
        (⨆ u ∈ sparseUnitBall p k, |⟪u, A.toEuclideanLin v⟫_ℝ|) ≤
          (1 - ε)⁻¹ * ⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))),
            |⟪u, A.toEuclideanLin v⟫_ℝ|) := by
  classical
  let η : ℝ≥0 := Real.toNNReal ε
  have hη_coe : (η : ℝ) = ε := Real.coe_toNNReal ε hε0.le
  have hη_ne : η ≠ 0 := (Real.toNNReal_pos.mpr hε0).ne'
  obtain ⟨Nk, hNk_sub, hNk_cov, hNk_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin k)))
      (r := 1) hη_ne subset_rfl
  rw [finrank_euclideanSpace_fin] at hNk_card
  let P := (Finset.univ : Finset (Fin p)).powersetCard k
  let liftSet : Finset (Fin p) → Finset (EuclideanSpace ℝ (Fin p)) := fun S ↦
    if hS : S.card = k then Nk.image (embedSparse hS) else ∅
  let N : Finset (EuclideanSpace ℝ (Fin p)) := P.biUnion liftSet
  have hN_sub : (↑N : Set (EuclideanSpace ℝ (Fin p))) ⊆ sparseUnitBall p k := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_biUnion] at hu
    obtain ⟨S, hSP, huS⟩ := hu
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSP).2
    simp only [liftSet, hScard, ↓reduceDIte, Finset.mem_image] at huS
    obtain ⟨w, hwNk, rfl⟩ := huS
    have hw_norm : ‖w‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using hNk_sub (Finset.mem_coe.mpr hwNk)
    exact mem_sparseUnitBall_iff.mpr
      ⟨(norm_embedSparse hScard w).trans_le hw_norm, l0Norm_embedSparse_le hScard w⟩
  have hN_card : (N.card : ℝ) ≤ ((1 + 2 / ε) * Real.exp 1 * (p : ℝ) / (k : ℝ)) ^ k := by
    have hcard_nat : N.card ≤ P.card * Nk.card := by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ S ∈ P, (liftSet S).card ≤ Nk.card := fun S hSP ↦ by
        simp only [liftSet, (Finset.mem_powersetCard.mp hSP).2, ↓reduceDIte]
        exact Finset.card_image_le
      simpa using Finset.sum_le_card_nsmul P (fun S ↦ (liftSet S).card) Nk.card hle
    have hchoose := ProbabilityTheory.choose_le_exp_mul_div_pow (d := p) hk1
    have hP_card : (P.card : ℝ) = (p.choose k : ℝ) := by simp [P, Finset.card_powersetCard]
    have hNk_card' : (Nk.card : ℝ) ≤ (1 + 2 / ε) ^ k := by
      simpa only [NNReal.coe_one, mul_one, hη_coe] using hNk_card
    calc (N.card : ℝ) ≤ (P.card : ℝ) * (Nk.card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (Real.exp 1 * (p : ℝ) / (k : ℝ)) ^ k * (1 + 2 / ε) ^ k := by
          rw [hP_card]; exact mul_le_mul hchoose hNk_card' (Nat.cast_nonneg _) (by positivity)
      _ = ((1 + 2 / ε) * Real.exp 1 * (p : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
  have hnet_prop : ∀ x ∈ sparseUnitBall p k, ∃ u ∈ N, ‖x - u‖ ≤ ε ∧ l0Norm (x - u) ≤ k := by
    intro x hx
    obtain ⟨hx_norm, hx_l0⟩ := mem_sparseUnitBall_iff.mp hx
    rw [l0Norm_def] at hx_l0
    obtain ⟨S, hS_sub_x, hScard⟩ :=
      Finset.exists_superset_card_eq hx_l0 (by simpa using hkp)
    let x' := extractSparse hScard x
    have hx_eq : embedSparse hScard x' = x := embedSparse_extractSparse_of_subset hScard hS_sub_x
    have hx'_ball : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [mem_closedBall_zero_iff, ← norm_embedSparse hScard x', hx_eq]; exact hx_norm
    obtain ⟨w, hw_mem, hw_dist⟩ := hNk_cov.exists_norm_sub_le hx'_ball
    refine ⟨embedSparse hScard w, Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩, ?_, ?_⟩
    · simp only [liftSet, hScard, ↓reduceDIte, Finset.mem_image]
      exact ⟨w, Finset.mem_coe.mp hw_mem, rfl⟩
    · rw [← hx_eq, ← embedSparse_sub hScard, norm_embedSparse, ← hη_coe]; exact hw_dist
    · rw [← hx_eq, ← embedSparse_sub hScard]; exact l0Norm_embedSparse_le hScard (x' - w)
  have hsigned : ∀ (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)),
      (⨆ u ∈ sparseUnitBall p k, ⟪u, A.toEuclideanLin v⟫_ℝ) ≤
        (1 - ε)⁻¹ * ⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))),
          ⟪u, A.toEuclideanLin v⟫_ℝ := by
    intro A v
    let y := A.toEuclideanLin v
    let ψ := ⨆ u ∈ sparseUnitBall p k, ⟪u, y⟫_ℝ
    let M := ⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))), ⟪u, y⟫_ℝ
    have hy_ub : ∀ u ∈ sparseUnitBall p k, ⟪u, y⟫_ℝ ≤ ‖y‖ := fun u hu ↦
      (le_abs_self _).trans ((abs_real_inner_le_norm u y).trans
        (mul_le_of_le_one_left (norm_nonneg y) (mem_sparseUnitBall_iff.mp hu).1))
    have hψ_nonneg : 0 ≤ ψ := by
      have h0 := le_ciSup_mem_of_mem (f := fun u ↦ ⟪u, y⟫_ℝ) (norm_nonneg y) hy_ub
        (zero_mem_sparseUnitBall p k)
      rwa [inner_zero_left] at h0
    have hpt : ∀ x ∈ sparseUnitBall p k, ⟪x, y⟫_ℝ ≤ ε * ψ + M := fun x hx ↦ by
      obtain ⟨u, huN, hdist, hl0⟩ := hnet_prop x hx
      have hu_le : ⟪u, y⟫_ℝ ≤ M := le_ciSup_mem_of_mem (f := fun z ↦ ⟪z, y⟫_ℝ) (norm_nonneg y)
        (fun z hz ↦ hy_ub z (hN_sub hz)) (Finset.mem_coe.mpr huN)
      have hdiff_le : ⟪x - u, y⟫_ℝ ≤ ε * ψ := by
        by_cases hxu : x - u = 0
        · rw [hxu, inner_zero_left]; positivity
        · have hpos : 0 < ‖x - u‖ := norm_pos_iff.mpr hxu
          let z := ‖x - u‖⁻¹ • (x - u)
          have hz_mem : z ∈ sparseUnitBall p k := mem_sparseUnitBall_iff.mpr ⟨by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'],
            (l0Norm_smul_le _ _).trans hl0⟩
          have hz_le : ⟪z, y⟫_ℝ ≤ ψ :=
            le_ciSup_mem_of_mem (f := fun w ↦ ⟪w, y⟫_ℝ) (norm_nonneg y) hy_ub hz_mem
          have hid : ⟪x - u, y⟫_ℝ = ‖x - u‖ * ⟪z, y⟫_ℝ := by
            dsimp only [z]
            rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          rw [hid]
          exact (mul_le_mul_of_nonneg_left hz_le hpos.le).trans
            (mul_le_mul_of_nonneg_right hdist hψ_nonneg)
      calc ⟪x, y⟫_ℝ = ⟪x - u, y⟫_ℝ + ⟪u, y⟫_ℝ := by rw [inner_sub_left]; ring
        _ ≤ ε * ψ + M := add_le_add hdiff_le hu_le
    have h0_le : 0 ≤ ε * ψ + M := by
      have h0 := hpt 0 (zero_mem_sparseUnitBall p k)
      rwa [inner_zero_left] at h0
    have hstep : ψ ≤ ε * ψ + M := ciSup_mem_le_of_le h0_le hpt
    exact (le_inv_mul_iff₀ (by linarith : 0 < 1 - ε)).mpr (by linarith)
  refine ⟨N, hN_sub, hN_card, hnet_prop, hsigned, fun A v ↦ ?_⟩
  let y := A.toEuclideanLin v
  have habs_ub : ∀ u ∈ sparseUnitBall p k, |⟪u, y⟫_ℝ| ≤ ‖y‖ := fun u hu ↦
    (abs_real_inner_le_norm u y).trans
      (mul_le_of_le_one_left (norm_nonneg y) (mem_sparseUnitBall_iff.mp hu).1)
  have hsym : (⨆ u ∈ sparseUnitBall p k, |⟪u, y⟫_ℝ|) ≤
      ⨆ u ∈ sparseUnitBall p k, ⟪u, y⟫_ℝ := by
    have hψ0 : 0 ≤ ⨆ u ∈ sparseUnitBall p k, ⟪u, y⟫_ℝ := by
      have h0 := le_ciSup_mem_of_mem (f := fun u ↦ ⟪u, y⟫_ℝ) (norm_nonneg y)
        (fun u hu ↦ (le_abs_self _).trans (habs_ub u hu)) (zero_mem_sparseUnitBall p k)
      rwa [inner_zero_left] at h0
    refine ciSup_mem_le_of_le hψ0 fun u hu ↦ ?_
    rcases le_total 0 ⟪u, y⟫_ℝ with hnn | hnp
    · rw [abs_of_nonneg hnn]
      exact le_ciSup_mem_of_mem (f := fun w ↦ ⟪w, y⟫_ℝ) (norm_nonneg y)
        (fun w hw ↦ (le_abs_self _).trans (habs_ub w hw)) hu
    · rw [abs_of_nonpos hnp, ← inner_neg_left]
      exact le_ciSup_mem_of_mem (f := fun w ↦ ⟪w, y⟫_ℝ) (norm_nonneg y)
        (fun w hw ↦ (le_abs_self _).trans (habs_ub w hw)) (neg_mem_sparseUnitBall hu)
  refine hsym.trans ((hsigned A v).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))))
  obtain ⟨u₀, hu₀N, _, _⟩ := hnet_prop 0 (zero_mem_sparseUnitBall p k)
  have hMabs0 : 0 ≤ ⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))), |⟪u, y⟫_ℝ| :=
    (abs_nonneg _).trans (le_ciSup_mem_of_mem (f := fun u ↦ |⟪u, y⟫_ℝ|) (norm_nonneg y)
      (fun u hu ↦ habs_ub u (hN_sub hu)) (Finset.mem_coe.mpr hu₀N))
  exact ciSup_mem_le_of_le hMabs0 fun u hu ↦
    (le_abs_self _).trans (le_ciSup_mem_of_mem (f := fun w ↦ |⟪w, y⟫_ℝ|) (norm_nonneg y)
      (fun w hw ↦ habs_ub w (hN_sub hw)) hu)

/-! ### 5. CUSUM Signal Profile Maximum and Global Linear Slope -/

/-- Exact CUSUM peak value at the true changepoint `t = z` (`1 ≤ z ≤ n - 1`). -/
theorem cusumFactor_at_changepoint {n p z : ℕ} (hz1 : 1 ≤ z) (hzn : z ≤ n - 1) :
    cusumFactor n p z z =
      4 * ((n : ℝ) - (p : ℝ)) * √((z : ℝ) * ((n : ℝ) - (z : ℝ))) / ((n : ℝ) * √(n : ℝ)) := by
  have hzn_lt : z < n := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
  have hnz_pos : (0 : ℝ) < (n : ℝ) - (z : ℝ) := sub_pos.mpr (by exact_mod_cast hzn_lt)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [cusumFactor_def]
  simp only [hz1, le_rfl, and_self, ↓reduceIte]
  have hsqrt : √((z : ℝ) / ((n : ℝ) * ((n : ℝ) - (z : ℝ)))) * ((n : ℝ) - (z : ℝ)) =
      √((z : ℝ) * ((n : ℝ) - (z : ℝ))) / √(n : ℝ) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
    field_simp
  rw [mul_assoc, hsqrt]; ring

private theorem cusum_branch_bound {n a b u v : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = n) (hu : 0 < u) (hv : 0 < v) (huv : u + v = n) (hbu : b ≤ u) :
    b * (u - b) / (2 * n * √n) ≤ √(a * b / n) - √(v / (n * u)) * b := by
  let A : ℝ := √(a * b / n)
  let B : ℝ := √(v / (n * u)) * b
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := by positivity
  have hA_le : A ≤ √n := Real.sqrt_le_sqrt ((div_le_iff₀ hn).mpr (by nlinarith))
  have hsq_diff : A ^ 2 - B ^ 2 = b * (u - b) / u := by
    dsimp only [A, B]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    rw [show a = n - b by linarith, show v = n - u by linarith]
    ring
  have hub_nn : 0 ≤ u - b := sub_nonneg.mpr hbu
  have hsq_nn : 0 ≤ A ^ 2 - B ^ 2 := by rw [hsq_diff]; positivity
  have hB_le_A : B ≤ A := by nlinarith [hA_pos, hB_pos]
  have hsq_ge : b * (u - b) / n ≤ A ^ 2 - B ^ 2 := by
    rw [hsq_diff]
    exact div_le_div_of_nonneg_left (mul_nonneg hb.le hub_nn) hu (by linarith)
  have hid : A - B = (A ^ 2 - B ^ 2) / (A + B) := by
    field_simp [(add_pos hA_pos hB_pos).ne']; ring
  rw [hid]
  calc b * (u - b) / (2 * n * √n)
      = (b * (u - b) / n) / (2 * √n) := by ring
    _ ≤ (A ^ 2 - B ^ 2) / (2 * √n) := by gcongr
    _ ≤ (A ^ 2 - B ^ 2) / (A + B) :=
        div_le_div_of_nonneg_left hsq_nn (add_pos hA_pos hB_pos) (by linarith)

/-- Global linear slope lower bound for the CUSUM profile `γ_t` across `1 ≤ t ≤ n - 1`. -/
theorem cusumFactor_sub_ge {n p z t : ℕ} (hp : p ≤ n) (hz1 : 1 ≤ z) (hzn : z ≤ n - 1)
    (ht1 : 1 ≤ t) (htn : t ≤ n - 1) :
    2 * (((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
        min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) *
        (|(t : ℝ) - (z : ℝ)| / √(n : ℝ)) ≤
      cusumFactor n p z z - cusumFactor n p z t := by
  have hzn_lt : z < n := by omega
  have htn_lt : t < n := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
  have hnz_pos : (0 : ℝ) < (n : ℝ) - (z : ℝ) := sub_pos.mpr (by exact_mod_cast hzn_lt)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast htn_lt)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnp_nn : (0 : ℝ) ≤ (n : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp)
  have hgz : cusumFactor n p z z =
      (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) * √((z : ℝ) * ((n : ℝ) - (z : ℝ)) / (n : ℝ)) := by
    rw [cusumFactor_at_changepoint hz1 hzn, Real.sqrt_div (by positivity)]; ring
  by_cases htz : t ≤ z
  · have htz_r : (t : ℝ) ≤ (z : ℝ) := by exact_mod_cast htz
    have hgt : cusumFactor n p z t = (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
        (√((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ)))) * ((n : ℝ) - (z : ℝ))) := by
      rw [cusumFactor_def]; simp only [ht1, htz, and_self, ↓reduceIte]; ring
    have hbr := cusum_branch_bound hn_pos hz_pos hnz_pos (by ring) hnt_pos ht_pos (by ring)
      (by linarith : (n : ℝ) - (z : ℝ) ≤ (n : ℝ) - (t : ℝ))
    rw [show ((n : ℝ) - (t : ℝ)) - ((n : ℝ) - (z : ℝ)) = (z : ℝ) - (t : ℝ) by ring] at hbr
    rw [hgz, hgt, ← mul_sub, show |(t : ℝ) - (z : ℝ)| = (z : ℝ) - (t : ℝ) by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    have hmin : min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) ≤
        ((n : ℝ) - (z : ℝ)) / (n : ℝ) := min_le_right _ _
    have hdiff_nn : (0 : ℝ) ≤ (z : ℝ) - (t : ℝ) := by linarith
    calc 2 * (((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
          min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) *
          (((z : ℝ) - (t : ℝ)) / √(n : ℝ))
        ≤ 2 * (((n : ℝ) - (p : ℝ)) / (n : ℝ)) * (((n : ℝ) - (z : ℝ)) / (n : ℝ)) *
            (((z : ℝ) - (t : ℝ)) / √(n : ℝ)) := by gcongr
      _ = (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
            (((n : ℝ) - (z : ℝ)) * ((z : ℝ) - (t : ℝ)) / (2 * (n : ℝ) * √(n : ℝ))) := by
            field_simp; ring
      _ ≤ (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
            (√((z : ℝ) * ((n : ℝ) - (z : ℝ)) / (n : ℝ)) -
              √((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ)))) * ((n : ℝ) - (z : ℝ))) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
  · have hzt : z < t := Nat.lt_of_not_le htz
    have hzt_r : (z : ℝ) < (t : ℝ) := by exact_mod_cast hzt
    have hgt : cusumFactor n p z t = (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
        (√(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ))) * (z : ℝ)) := by
      rw [cusumFactor_def]; simp only [htz, hzt, htn, and_false, and_self, ↓reduceIte]; ring
    have hbr := cusum_branch_bound hn_pos hnz_pos hz_pos (by ring) ht_pos hnt_pos (by ring) hzt_r.le
    rw [show ((n : ℝ) - (z : ℝ)) * (z : ℝ) = (z : ℝ) * ((n : ℝ) - (z : ℝ)) by ring] at hbr
    rw [hgz, hgt, ← mul_sub, show |(t : ℝ) - (z : ℝ)| = (t : ℝ) - (z : ℝ) by
      rw [abs_of_nonneg (by linarith)]]
    have hmin : min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) ≤
        (z : ℝ) / (n : ℝ) := min_le_left _ _
    have hdiff_nn : (0 : ℝ) ≤ (t : ℝ) - (z : ℝ) := by linarith
    calc 2 * (((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
          min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) *
          (((t : ℝ) - (z : ℝ)) / √(n : ℝ))
        ≤ 2 * (((n : ℝ) - (p : ℝ)) / (n : ℝ)) * ((z : ℝ) / (n : ℝ)) *
            (((t : ℝ) - (z : ℝ)) / √(n : ℝ)) := by gcongr
      _ = (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
            ((z : ℝ) * ((t : ℝ) - (z : ℝ)) / (2 * (n : ℝ) * √(n : ℝ))) := by field_simp; ring
      _ ≤ (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
            (√((z : ℝ) * ((n : ℝ) - (z : ℝ)) / (n : ℝ)) -
              √(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ))) * (z : ℝ)) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)

/-- The CUSUM profile `t ↦ cusumFactor n p z t` attains its maximum over `1 ≤ t ≤ n - 1` at the
true changepoint `t = z` whenever `p ≤ n`. -/
theorem cusumFactor_le_at_changepoint {n p z t : ℕ} (hz0 : 0 < z) (hzn : z < n)
    (hp : p ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n - 1) :
    cusumFactor n p z t ≤ cusumFactor n p z z := by
  have hsub := cusumFactor_sub_ge (z := z) hp (by omega) (by omega) ht1 htn
  have hnp : (0 : ℝ) ≤ (n : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp)
  have hnz : (0 : ℝ) ≤ (n : ℝ) - (z : ℝ) := sub_nonneg.mpr (by exact_mod_cast hzn.le)
  have hnn : 0 ≤ 2 * (((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
      min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) *
      (|(t : ℝ) - (z : ℝ)| / √(n : ℝ)) := by positivity
  linarith

/-! ### 6. Soft-Thresholded Rank-1 SVD Perturbation and Support Localization -/

/-- Under entrywise bounded perturbation `|Q_{j, t} - θ_j γ_t| ≤ lam`, soft-thresholding kills
every row `j` outside `l0Support θ`. -/
theorem softThresholdMatrix_apply_eq_zero_of_notMem_l0Support {p : ℕ} {ι : Type*}
    {Q : Matrix (Fin p) ι ℝ} {θ : EuclideanSpace ℝ (Fin p)} {γ : ι → ℝ} {lam : ℝ}
    (hQ : ∀ j : Fin p, ∀ t : ι, |Q j t - θ j * γ t| ≤ lam)
    {j : Fin p} (hj : j ∉ l0Support θ) (t : ι) :
    softThresholdMatrix lam Q j t = 0 := by
  have hθj : θ j = 0 := by by_contra hne; exact hj (mem_l0Support_iff.mpr hne)
  rw [softThresholdMatrix_apply]
  exact Real.softThreshold_of_abs_le (by simpa [hθj] using hQ j t)

/-- Whenever `softThresholdMatrix lam Q ≠ 0` and `|Q_{j, t} - θ_j γ_t| ≤ lam` entrywise, any
leading left singular vector `vHat` of `softThresholdMatrix lam Q` is supported in `l0Support θ`. -/
theorem l0Support_subset_of_isLeadingLeftSingularVec_softThresholdMatrix {p : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix (Fin p) ι ℝ}
    {θ vHat : EuclideanSpace ℝ (Fin p)} {γ : ι → ℝ} {lam : ℝ}
    (hQ : ∀ j : Fin p, ∀ t : ι, |Q j t - θ j * γ t| ≤ lam)
    (hM : softThresholdMatrix lam Q ≠ 0)
    (hv : IsLeadingLeftSingularVec (softThresholdMatrix lam Q) vHat) :
    l0Support vHat ⊆ l0Support θ := by
  let M := softThresholdMatrix lam Q
  let S := l0Support θ
  obtain ⟨hv_norm, hv_op⟩ := isLeadingLeftSingularVec_iff.mp hv
  have hσ_pos : 0 < Matrix.spectralNorm M := lt_of_le_of_ne (Matrix.spectralNorm_nonneg M)
    (Ne.symm ((Matrix.spectralNorm_eq_zero_iff M).not.mpr hM))
  have hMT_eq : Mᵀ.toEuclideanLin vHat = Mᵀ.toEuclideanLin (restrictVec S vHat) := by
    ext t
    change (Mᵀ *ᵥ vHat.ofLp) t = (Mᵀ *ᵥ (restrictVec S vHat).ofLp) t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [restrictVec_apply, hj]
    · have h0 := softThresholdMatrix_apply_eq_zero_of_notMem_l0Support hQ hj t
      dsimp only [M]; rw [h0, zero_mul, zero_mul]
  have h1 : 1 ≤ ‖restrictVec S vHat‖ := by
    have hle : Matrix.spectralNorm M ≤ Matrix.spectralNorm M * ‖restrictVec S vHat‖ := by
      calc Matrix.spectralNorm M = ‖Mᵀ.toEuclideanLin (restrictVec S vHat)‖ := by
            rw [← hv_op, hMT_eq]
        _ ≤ Matrix.spectralNorm M * ‖restrictVec S vHat‖ := by
            simpa [Matrix.spectralNorm_transpose] using
              Matrix.norm_toEuclideanLin_le_spectralNorm Mᵀ (restrictVec S vHat)
    nlinarith
  have hpyth : ‖restrictVec S vHat‖ ^ 2 + ‖restrictVec Sᶜ vHat‖ ^ 2 = 1 := by
    rw [norm_sq_restrictVec, norm_sq_restrictVec]
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p)) (· ∈ S)
      (fun j ↦ (vHat j) ^ 2)
    rw [show Finset.univ.filter (· ∈ S) = S by ext j; simp,
      show Finset.univ.filter (fun j ↦ j ∉ S) = Sᶜ by ext j; simp] at h
    rw [h]
    have hns := EuclideanSpace.norm_sq_eq vHat
    simp only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] at hns; exact hns.symm
  have hcompl0 : restrictVec Sᶜ vHat = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  intro j hj
  by_contra hnot
  have hvj : vHat j = 0 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z j) hcompl0
    rw [PiLp.zero_apply, restrictVec_apply] at h1
    have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hnot
    simpa only [hjc, ↓reduceIte] using h1
  exact mem_l0Support_iff.mp hj hvj

/-- Support-size (`ℓ_0`) and `ℓ_1`-norm bounds for any leading left singular vector of a nonzero
soft-thresholded matrix under `l0Norm θ ≤ k`. -/
theorem l0Norm_and_l1_le_of_isLeadingLeftSingularVec_softThresholdMatrix {p k : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix (Fin p) ι ℝ}
    {θ vHat : EuclideanSpace ℝ (Fin p)} {γ : ι → ℝ} {lam : ℝ}
    (hθk : l0Norm θ ≤ k) (hQ : ∀ j : Fin p, ∀ t : ι, |Q j t - θ j * γ t| ≤ lam)
    (hM : softThresholdMatrix lam Q ≠ 0)
    (hv : IsLeadingLeftSingularVec (softThresholdMatrix lam Q) vHat) :
    l0Norm vHat ≤ k ∧ ∑ j : Fin p, |vHat j| ≤ √(k : ℝ) := by
  have hsub := l0Support_subset_of_isLeadingLeftSingularVec_softThresholdMatrix hQ hM hv
  have hl0 : l0Norm vHat ≤ k := by
    rw [l0Norm_def] at hθk ⊢; exact (Finset.card_le_card hsub).trans hθk
  refine ⟨hl0, ?_⟩
  let S := l0Support vHat
  have hsum_eq : ∑ j : Fin p, |vHat j| = ∑ j ∈ S, |vHat j| * 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have ha : ∑ x ∈ Finset.univ.filter (· ∈ S), |vHat x| = ∑ j ∈ S, |vHat j| * 1 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    have hb : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S), |vHat x| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hvj : vHat j = 0 := by
          by_contra hne; exact (Finset.mem_filter.mp hj).2 (mem_l0Support_iff.mpr hne)
        simp [hvj]
    linarith
  have hsq_le : ∑ j ∈ S, |vHat j| ^ 2 ≤ 1 := by
    simp only [sq_abs]
    calc ∑ j ∈ S, (vHat j) ^ 2 ≤ ∑ j : Fin p, (vHat j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (vHat j)
      _ = 1 := by
          have := EuclideanSpace.norm_sq_eq vHat
          simp only [Real.norm_eq_abs, sq_abs, (isLeadingLeftSingularVec_iff.mp hv).1,
            one_pow] at this
          exact this.symm
  have hcard_le : (∑ _ ∈ S, (1 : ℝ) ^ 2) ≤ (k : ℝ) := by
    rw [l0Norm_def] at hl0
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hl0
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [hsum_eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun j ↦ |vHat j|) (fun _ ↦ (1 : ℝ))).trans
    ((mul_le_mul hsq_le hcard_le (by positivity) zero_le_one).trans_eq (one_mul _))

/-- Squared Frobenius error bound `∑_{j, t} (soft(Q, lam)_{j, t} - θ_j γ_t)^2 ≤ k |ι| (2 lam)^2`
under `l0Norm θ ≤ k` and entrywise error `≤ lam`. -/
theorem sum_sq_softThresholdMatrix_sub_le {p k : ℕ} {ι : Type*} [Fintype ι]
    {Q : Matrix (Fin p) ι ℝ} {θ : EuclideanSpace ℝ (Fin p)} {γ : ι → ℝ} {lam : ℝ}
    (hθk : l0Norm θ ≤ k) (hQ : ∀ j : Fin p, ∀ t : ι, |Q j t - θ j * γ t| ≤ lam) :
    ∑ j : Fin p, ∑ t : ι, (softThresholdMatrix lam Q j t - θ j * γ t) ^ 2 ≤
      (k : ℝ) * (Fintype.card ι : ℝ) * (2 * lam) ^ 2 := by
  let S := l0Support θ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
      ∑ t : ι, (softThresholdMatrix lam Q j t - θ j * γ t) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t _ ↦ by
      have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
      have hθj : θ j = 0 := by by_contra hne; exact hnot (mem_l0Support_iff.mpr hne)
      rw [softThresholdMatrix_apply_eq_zero_of_notMem_l0Support hQ hnot t, hθj]; simp
  rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hrow : ∀ j ∈ S, ∑ t : ι, (softThresholdMatrix lam Q j t - θ j * γ t) ^ 2 ≤
      (Fintype.card ι : ℝ) * (2 * lam) ^ 2 := fun j _ ↦ by
    calc ∑ t : ι, (softThresholdMatrix lam Q j t - θ j * γ t) ^ 2
        ≤ ∑ _t : ι, (2 * lam) ^ 2 := Finset.sum_le_sum fun t _ ↦ by
          rw [softThresholdMatrix_apply, show Q j t = θ j * γ t + (Q j t - θ j * γ t) by ring]
          exact (Real.sq_softThreshold_add_sub_le_min (hQ j t)).trans
            ((min_le_right _ _).trans_eq (by ring))
      _ = (Fintype.card ι : ℝ) * (2 * lam) ^ 2 := by simp
  rw [l0Norm_def] at hθk
  have hS_le : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hθk
  calc ∑ j ∈ S, ∑ t : ι, (softThresholdMatrix lam Q j t - θ j * γ t) ^ 2
      ≤ ∑ _j ∈ S, (Fintype.card ι : ℝ) * (2 * lam) ^ 2 := Finset.sum_le_sum hrow
    _ = (S.card : ℝ) * ((Fintype.card ι : ℝ) * (2 * lam) ^ 2) := by simp
    _ ≤ (k : ℝ) * ((Fintype.card ι : ℝ) * (2 * lam) ^ 2) := by gcongr
    _ = (k : ℝ) * (Fintype.card ι : ℝ) * (2 * lam) ^ 2 := by ring

open scoped Matrix.Norms.Frobenius in
private theorem spectralNorm_le_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (E : Matrix m n ℝ) : Matrix.spectralNorm E ≤ √(∑ i : m, ∑ j : n, (E i j) ^ 2) := by
  have hsq : ‖E‖ ^ 2 = ∑ i : m, ∑ j : n, (E i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (E i j)).symm
  exact (Matrix.spectralNorm_le_frobenius_norm E).trans_eq
    (by rw [← hsq, Real.sqrt_sq (norm_nonneg E)])

/-- Spectral-norm perturbation bound
`‖soft(Q, lam) - θ γ^\top‖_op ≤ 2 lam √(k |ι|)` under `0 ≤ lam`, `l0Norm θ ≤ k`, and entrywise
error `≤ lam`. -/
theorem spectralNorm_softThresholdMatrix_sub_le {p k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Q : Matrix (Fin p) ι ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {γ : ι → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hθk : l0Norm θ ≤ k)
    (hQ : ∀ j : Fin p, ∀ t : ι, |Q j t - θ j * γ t| ≤ lam) :
    Matrix.spectralNorm (softThresholdMatrix lam Q - Matrix.of fun j t ↦ θ j * γ t) ≤
      2 * lam * √((k : ℝ) * (Fintype.card ι : ℝ)) := by
  refine (spectralNorm_le_sqrt_sum_sq _).trans ?_
  calc √(∑ j : Fin p, ∑ t : ι,
        ((softThresholdMatrix lam Q - Matrix.of fun j t ↦ θ j * γ t) j t) ^ 2)
      ≤ √((k : ℝ) * (Fintype.card ι : ℝ) * (2 * lam) ^ 2) :=
        Real.sqrt_le_sqrt (by simpa using sum_sq_softThresholdMatrix_sub_le hθk hQ)
    _ = 2 * lam * √((k : ℝ) * (Fintype.card ι : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]

/-- Sign-aligned Euclidean chord bound: for unit `vHat` and `θ ≠ 0` with `0 ≤ ⟪vHat, θ⟫_ℝ`,
`‖vHat - θ / ‖θ‖_2‖_2 ≤ 2 sin ∠(vHat, θ)`. -/
theorem norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg {p : ℕ}
    {vHat θ : EuclideanSpace ℝ (Fin p)} (hv : ‖vHat‖ = 1) (hθ : θ ≠ 0)
    (hinner : 0 ≤ ⟪vHat, θ⟫_ℝ) :
    ‖vHat - ‖θ‖⁻¹ • θ‖ ≤ 2 * sinAngle vHat θ := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let v := ‖θ‖⁻¹ • θ
  have hv_unit : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
  let c := ⟪vHat, v⟫_ℝ
  have hc_eq : ⟪vHat, θ⟫_ℝ / (‖vHat‖ * ‖θ‖) = c := by
    dsimp only [c, v]; rw [real_inner_smul_right, hv, one_mul, div_eq_inv_mul]
  have hc_nn : 0 ≤ c := by rw [← hc_eq, hv, one_mul]; exact div_nonneg hinner hθ_pos.le
  have hc_le1 : c ≤ 1 := (le_abs_self c).trans
    ((abs_real_inner_le_norm vHat v).trans_eq (by rw [hv, hv_unit, mul_one]))
  have h1_sub : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hsin_sq : (2 * sinAngle vHat θ) ^ 2 = 4 * (1 - c ^ 2) := by
    rw [sinAngle_def, hc_eq, mul_pow, Real.sq_sqrt h1_sub]; ring
  have hsin_nn : 0 ≤ 2 * sinAngle vHat θ := by rw [sinAngle_def]; positivity
  refine (sq_le_sq₀ (norm_nonneg _) hsin_nn).mp ?_
  rw [norm_sub_sq_real, hv, hv_unit, hsin_sq]
  change 1 ^ 2 - 2 * c + 1 ^ 2 ≤ 4 * (1 - c ^ 2); nlinarith

/-- Sign-free Euclidean chord bound `min ‖vHat - θ / ‖θ‖‖ ‖vHat + θ / ‖θ‖‖ ≤ 2 sin ∠(vHat, θ)`
for any unit vector `vHat` and `θ ≠ 0`. -/
theorem min_norm_sub_add_le_two_mul_sinAngle {p : ℕ}
    {vHat θ : EuclideanSpace ℝ (Fin p)} (hv : ‖vHat‖ = 1) (hθ : θ ≠ 0) :
    min ‖vHat - ‖θ‖⁻¹ • θ‖ ‖vHat + ‖θ‖⁻¹ • θ‖ ≤ 2 * sinAngle vHat θ := by
  rcases le_total 0 ⟪vHat, θ⟫_ℝ with hpos | hneg
  · exact (min_le_left _ _).trans (norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg hv hθ hpos)
  · refine (min_le_right _ _).trans ?_
    rw [show ‖vHat + ‖θ‖⁻¹ • θ‖ = ‖-vHat - ‖θ‖⁻¹ • θ‖ by
          rw [← norm_neg (vHat + ‖θ‖⁻¹ • θ)]; congr 1; abel,
        show sinAngle vHat θ = sinAngle (-vHat) θ by
          rw [sinAngle_def, sinAngle_def, inner_neg_left, norm_neg, neg_div, neg_sq]]
    exact norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg (by rw [norm_neg, hv]) hθ
      (by rw [inner_neg_left]; linarith)

private theorem isTopLeftSingularBasis_col_of_isLeading {p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix (Fin p) ι ℝ} {vHat : EuclideanSpace ℝ (Fin p)}
    (hv : IsLeadingLeftSingularVec M vHat) :
    M.IsTopLeftSingularBasis 1 (Matrix.of fun j (_ : Fin 1) ↦ vHat j) := by
  obtain ⟨hv_norm, hv_op⟩ := isLeadingLeftSingularVec_iff.mp hv
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hv0 : vHat = 0 := by ext j; exact Fin.elim0 ⟨j.1, by omega⟩
    simp [hv0] at hv_norm
  let Uhat : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ vHat j
  have hUhat_apply : ∀ c : EuclideanSpace ℝ (Fin 1),
      Uhat.toEuclideanLin c = c 0 • vHat := fun c ↦ by
    ext j
    change (Uhat *ᵥ c.ofLp) j = c 0 * vHat j
    simp [Uhat, Matrix.mulVec, dotProduct, mul_comm]
  have hrange : LinearMap.range Uhat.toEuclideanLin = ℝ ∙ vHat := Submodule.ext fun x ↦ by
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton, hUhat_apply]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, hc⟩, fun ⟨r, hr⟩ ↦ ⟨WithLp.toLp 2 fun _ ↦ r, hr⟩⟩
  have hUhat_orth : Uhat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i₁ i₂; fin_cases i₁; fin_cases i₂
    have hsq : ∑ j : Fin p, (vHat j) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq vHat
      simp only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] at this; exact this.symm
    simpa [Uhat, Matrix.mul_apply, sq] using hsq
  have hMMv := mul_transpose_toEuclideanLin_of_isLeading hv
  have hinv : ∀ x ∈ LinearMap.range Uhat.toEuclideanLin,
      (M * Mᵀ).toEuclideanLin x ∈ LinearMap.range Uhat.toEuclideanLin := by
    intro x hx; rw [hrange] at hx ⊢
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hMMv, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨r * (Matrix.spectralNorm M) ^ 2, rfl⟩
  have hlow : ∀ x ∈ LinearMap.range Uhat.toEuclideanLin,
      (if (1 : ℕ) = 0 then 0 else M.singularValue (1 - 1)) * ‖x‖ ≤ ‖Mᵀ.toEuclideanLin x‖ := by
    intro x hx; rw [hrange] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Matrix.singularValue_zero_eq_spectralNorm,
      map_smul, norm_smul, hv_norm, mul_one, hv_op, mul_comm]
    exact le_rfl
  have hup : ∀ y ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ,
      ‖Mᵀ.toEuclideanLin y‖ ≤ M.singularValue 1 * ‖y‖ := by
    obtain ⟨U₁, hU₁⟩ := Matrix.exists_isTopLeftSingularBasis M (r := 1) (by simpa using hp1)
    rcases eq_or_lt_of_le (M.singularValue_antitone zero_le_one) with htie | hgap
    · intro y _
      exact (Matrix.norm_toEuclideanLin_le_spectralNorm Mᵀ y).trans_eq
        (by rw [Matrix.spectralNorm_transpose, ← Matrix.singularValue_zero_eq_spectralNorm, htie])
    · let L₁ := LinearMap.range U₁.toEuclideanLin
      let v₁ := L₁.starProjection vHat
      let w₁ := L₁ᗮ.starProjection vHat
      have hv_split : v₁ + w₁ = vHat := Submodule.starProjection_add_starProjection_orthogonal vHat
      have horth_vw : ⟪v₁, w₁⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal
        (L₁.starProjection_apply_mem vHat) (L₁ᗮ.starProjection_apply_mem vHat)
      have hnorm_vw : ‖v₁‖ ^ 2 + ‖w₁‖ ^ 2 = 1 := by
        have := norm_add_sq_real v₁ w₁
        rw [hv_split, hv_norm, one_pow, horth_vw, mul_zero, add_zero] at this; exact this.symm
      have horth_M : ⟪Mᵀ.toEuclideanLin v₁, Mᵀ.toEuclideanLin w₁⟫_ℝ = 0 := by
        have hM_adj : ⟪(M * Mᵀ).toEuclideanLin v₁, w₁⟫_ℝ =
            ⟪Mᵀ.toEuclideanLin v₁, Mᵀ.toEuclideanLin w₁⟫_ℝ := by
          rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_transpose_eq]
        rw [← hM_adj]
        exact Submodule.inner_right_of_mem_orthogonal
          (hU₁.2.1 v₁ (L₁.starProjection_apply_mem vHat)) (L₁ᗮ.starProjection_apply_mem vHat)
      have hMv_sq : (M.singularValue 0) ^ 2 =
          ‖Mᵀ.toEuclideanLin v₁‖ ^ 2 + ‖Mᵀ.toEuclideanLin w₁‖ ^ 2 := by
        have := norm_add_sq_real (Mᵀ.toEuclideanLin v₁) (Mᵀ.toEuclideanLin w₁)
        rw [← map_add, hv_split, hv_op, ← Matrix.singularValue_zero_eq_spectralNorm, horth_M,
          mul_zero, add_zero] at this; exact this
      have hv₁_b : ‖Mᵀ.toEuclideanLin v₁‖ ^ 2 ≤ (M.singularValue 0) ^ 2 * ‖v₁‖ ^ 2 := by
        have h := Matrix.norm_toEuclideanLin_le_spectralNorm Mᵀ v₁
        rw [Matrix.spectralNorm_transpose, ← Matrix.singularValue_zero_eq_spectralNorm] at h
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
      have hw₁_b : ‖Mᵀ.toEuclideanLin w₁‖ ^ 2 ≤ (M.singularValue 1) ^ 2 * ‖w₁‖ ^ 2 := by
        have hw₁_le := hU₁.2.2.2 w₁ (L₁ᗮ.starProjection_apply_mem vHat)
        exact (pow_le_pow_left₀ (norm_nonneg _) hw₁_le 2).trans_eq (mul_pow _ _ 2)
      have hw₁_zero : w₁ = 0 := by
        have hgap_sq := pow_lt_pow_left₀ hgap (M.singularValue_nonneg 1) two_ne_zero
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
      have hsame : LinearMap.range Uhat.toEuclideanLin = L₁ :=
        Submodule.eq_of_le_of_finrank_eq
          (by rw [hrange, Submodule.span_singleton_le_iff_mem, ← hv_split, hw₁_zero, add_zero]
              exact L₁.starProjection_apply_mem vHat)
          (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
                ← Matrix.rank_eq_finrank_range_toEuclideanLin, hUhat_orth.rank_eq_card,
                hU₁.1.rank_eq_card])
      rw [hsame]; exact hU₁.2.2.2
  exact (Matrix.isTopLeftSingularBasis_def M 1 Uhat).mpr ⟨hUhat_orth, hinv, hlow, hup⟩

/-- Soft-thresholded rank-1 Wedin `sin ∠` and Euclidean chord perturbation bounds: when `θ ≠ 0`,
`∑_t γ_t^2 > 0`, `l0Norm θ ≤ k`, and `|Q_{j, t} - θ_j γ_t| ≤ lam` entrywise, any leading left
singular vector `vHat` of `softThresholdMatrix lam Q` satisfies
`sin ∠(vHat, θ) ≤ 4 lam √(k |ι|) / (‖θ‖_2 √(∑_t γ_t^2))` and
`min ‖vHat - θ / ‖θ‖_2‖_2 ‖vHat + θ / ‖θ‖_2‖_2 ≤ 2 sin ∠(vHat, θ)`. -/
theorem sinAngle_le_of_softThresholdMatrix {p k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Q : Matrix (Fin p) ι ℝ}
    {θ vHat : EuclideanSpace ℝ (Fin p)} {γ : ι → ℝ} {lam : ℝ}
    (hθ : θ ≠ 0) (hγ : 0 < ∑ t : ι, (γ t) ^ 2) (hθk : l0Norm θ ≤ k)
    (hQ : ∀ j : Fin p, ∀ t : ι, |Q j t - θ j * γ t| ≤ lam)
    (hv : IsLeadingLeftSingularVec (softThresholdMatrix lam Q) vHat) :
    sinAngle vHat θ ≤
      (4 * lam * √((k : ℝ) * (Fintype.card ι : ℝ))) / (‖θ‖ * √(∑ t : ι, (γ t) ^ 2)) ∧
      min ‖vHat - ‖θ‖⁻¹ • θ‖ ‖vHat + ‖θ‖⁻¹ • θ‖ ≤ 2 * sinAngle vHat θ := by
  obtain ⟨hv_norm, _⟩ := isLeadingLeftSingularVec_iff.mp hv
  refine ⟨?_, min_norm_sub_add_le_two_mul_sinAngle hv_norm hθ⟩
  have hp1 : 1 ≤ p := by
    by_contra hp0; exact hθ (by ext j; exact Fin.elim0 ⟨j.1, by omega⟩)
  have hι_ne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hγ
  obtain ⟨t₀⟩ := hι_ne
  have hlam : 0 ≤ lam := (abs_nonneg _).trans (hQ ⟨0, hp1⟩ t₀)
  let M₀ : Matrix (Fin p) ι ℝ := Matrix.of fun j t ↦ θ j * γ t
  let M : Matrix (Fin p) ι ℝ := softThresholdMatrix lam Q
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let g : EuclideanSpace ℝ ι := WithLp.toLp 2 γ
  have hg_norm : ‖g‖ = √(∑ t : ι, (γ t) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg g), EuclideanSpace.norm_sq_eq]
    simp [g, Real.norm_eq_abs, sq_abs]
  have hg_pos : 0 < ‖g‖ := by rw [hg_norm]; exact Real.sqrt_pos.mpr hγ
  let v := ‖θ‖⁻¹ • θ
  have hv_unit : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
  have hθ_coord : ∀ j : Fin p, θ j = ‖θ‖ * v j := fun j ↦ by
    dsimp only [v]
    rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul]
  have hM₀_apply : ∀ y : EuclideanSpace ℝ ι, M₀.toEuclideanLin y = (⟪g, y⟫_ℝ * ‖θ‖) • v :=
      fun y ↦ by
    ext j
    change (M₀ *ᵥ y.ofLp) j = (⟪g, y⟫_ℝ * ‖θ‖) * v j
    rw [mul_assoc, ← hθ_coord j, mul_comm _ (θ j)]
    simp only [M₀, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, g]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hM₀_spec : M₀.singularValue 0 = ‖θ‖ * ‖g‖ := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    refine le_antisymm ((Matrix.spectralNorm_le_iff (by positivity)).mpr fun y ↦ ?_) ?_
    · rw [hM₀_apply y, norm_smul, Real.norm_eq_abs, hv_unit, mul_one, abs_mul, abs_of_pos hθ_pos]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g y) hθ_pos.le).trans_eq (by ring)
    · have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M₀ g
      rw [hM₀_apply g, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hv_unit, mul_one,
        abs_of_pos (by positivity)] at hle
      nlinarith
  have hM₀_rank : M₀.rank = 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hrange : LinearMap.range M₀.toEuclideanLin = ℝ ∙ v := Submodule.ext fun x ↦ by
      simp only [LinearMap.mem_range, Submodule.mem_span_singleton, hM₀_apply]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟪g, y⟫_ℝ * ‖θ‖, hy⟩, fun ⟨r, hr⟩ ↦ ?_⟩
      refine ⟨(r / (‖g‖ ^ 2 * ‖θ‖)) • g, ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← hr]
      congr 1
      have hne1 : ‖g‖ ≠ 0 := hg_pos.ne'
      have hne2 : ‖θ‖ ≠ 0 := hθ_pos.ne'
      field_simp
    rw [hrange]; exact finrank_span_singleton fun hv0 ↦ by simp [hv0] at hv_unit
  let U : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
  let Uhat : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ vHat j
  have hv_sum : ∑ i : Fin p, (v i) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    simp only [Real.norm_eq_abs, sq_abs, hv_unit, one_pow] at this; exact this.symm
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i₁ i₂; fin_cases i₁; fin_cases i₂
    simpa [U, Matrix.mul_apply, sq] using hv_sum
  have hU_top : M₀.IsTopLeftSingularBasis 1 U := by
    refine (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hM₀_rank U).mpr ⟨hU_orth, ?_⟩
    ext j t
    change (∑ k₁ : Fin p, (∑ r : Fin 1, U j r * Uᵀ r k₁) * M₀ k₁ t) = M₀ j t
    simp only [Fin.sum_univ_one, U, Matrix.of_apply, Matrix.transpose_apply, M₀]
    calc (∑ i : Fin p, v j * v i * (θ i * γ t))
        = v j * ‖θ‖ * γ t * ∑ i : Fin p, (v i) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ_coord i]; ring
      _ = θ j * γ t := by rw [hv_sum, mul_one, mul_comm (v j), ← hθ_coord j]
  have hwedin := Matrix.spectralNorm_proj_sub_le_two_mul_div le_rfl hM₀_rank hU_top
    (isTopLeftSingularBasis_col_of_isLeading hv)
  rw [Nat.sub_self, hM₀_spec] at hwedin
  have hsin_eq : sinAngle vHat θ = ‖(U * Uᵀ - Uhat * Uhatᵀ).toEuclideanLin vHat‖ := by
    let c := ⟪vHat, v⟫_ℝ
    have hc_eq : ⟪vHat, θ⟫_ℝ / (‖vHat‖ * ‖θ‖) = c := by
      dsimp only [c, v]; rw [real_inner_smul_right, hv_norm, one_mul, div_eq_inv_mul]
    have hdiff_vec : (U * Uᵀ - Uhat * Uhatᵀ).toEuclideanLin vHat = c • v - vHat := by
      ext j
      have hUv : ∑ i : Fin p, v i * vHat i = c := by
        simp only [c, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hUhatv : ∑ i : Fin p, vHat i * vHat i = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq vHat
        simp only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] at hsq
        simpa only [sq] using hsq.symm
      change ((U * Uᵀ - Uhat * Uhatᵀ) *ᵥ vHat.ofLp) j = c * v j - vHat j
      rw [Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, U, Uhat, Matrix.of_apply,
        Matrix.transpose_apply, hUv, hUhatv, mul_one]
      ring
    have hnorm_sq : ‖c • v - vHat‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv_unit, hv_norm, mul_one, one_pow,
        sq_abs, real_inner_smul_left, real_inner_comm vHat v]
      change c ^ 2 - 2 * (c * c) + 1 = 1 - c ^ 2; ring
    rw [sinAngle_def, hc_eq, hdiff_vec, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hpert := spectralNorm_softThresholdMatrix_sub_le hlam hθk hQ
  calc sinAngle vHat θ
      ≤ Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) := by
        rw [hsin_eq]
        simpa [hv_norm] using
          Matrix.norm_toEuclideanLin_le_spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) vHat
    _ ≤ 2 * Matrix.spectralNorm (M - M₀) / (‖θ‖ * ‖g‖) := hwedin
    _ ≤ 2 * (2 * lam * √((k : ℝ) * (Fintype.card ι : ℝ))) / (‖θ‖ * ‖g‖) := by gcongr
    _ = (4 * lam * √((k : ℝ) * (Fintype.card ι : ℝ))) / (‖θ‖ * √(∑ t : ι, (γ t) ^ 2)) := by
        rw [hg_norm]; ring

end Papers.arxiv_2208_06326

end
