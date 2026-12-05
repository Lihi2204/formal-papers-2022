module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2210_12573.Defs

/-!
# Linear `TGCR(m)` Subspace Optimality and Symmetric Short-Term Recurrence (`arXiv:2210.12573v1`)

Krylov subspace optimality, `GCR` / `GMRES` equivalence, and symmetric short-term recurrence of
linear `TGCR(m)` from Section 3.1 (`method.tex`) and Appendix B.1 (`supplement.tex`) of
`arXiv:2210.12573v1`, proved under standard Lean axioms on `EuclideanSpace ℝ I`, `Matrix I I ℝ`,
`Module.End.krylovSubspace`, and `Matrix.gmresIterate`.

## Main declarations

- `Papers.«arxiv-2210.12573».tgcrV_eq_toEuclideanLin_tgcrP`,
  `Papers.«arxiv-2210.12573».tgcrR_eq_linearResidual`,
  `Papers.«arxiv-2210.12573».norm_tgcrV_eq_one_of_ne_zero`,
  `Papers.«arxiv-2210.12573».tgcrPreVec_eq_mgs_v`,
  `Papers.«arxiv-2210.12573».inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le`
- `Papers.«arxiv-2210.12573».isLeast_linearResidual_of_krylov_orthog`,
  `Papers.«arxiv-2210.12573».krylov_orthog_iter_succ`,
  `Papers.«arxiv-2210.12573».tgcrX_eq_gcrX_of_le`,
  `Papers.«arxiv-2210.12573».tgcrR_eq_gcrR_of_le`
- `Papers.«arxiv-2210.12573».span_tgcrP_eq_krylovSubspace`,
  `Papers.«arxiv-2210.12573».orthonormal_toEuclideanLin_tgcrP`,
  `Papers.«arxiv-2210.12573».inner_toEuclideanLin_tgcrP_eq_ite`,
  `Papers.«arxiv-2210.12573».tgcrX_sub_mem_krylovSubspace`,
  `Papers.«arxiv-2210.12573».tgcrX_isLeast_linearResidual_of_le`,
  `Papers.«arxiv-2210.12573».tgcrX_eq_gmresIterate_of_le`,
  `Papers.«arxiv-2210.12573».tgcrOneBased_not_optimal_counterexample`,
  `Papers.«arxiv-2210.12573».tgcr_km_typo_counterexample`
- `Papers.«arxiv-2210.12573».tgcr_symm_stagnation_of_tgcrAlpha_eq_zero`,
  `Papers.«arxiv-2210.12573».tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm`,
  `Papers.«arxiv-2210.12573».tgcrV_ne_zero_of_tgcrAlpha_one_ne_zero`,
  `Papers.«arxiv-2210.12573».tgcrV_ne_zero_and_tgcrAlpha_ne_zero_of_posDef`,
  `Papers.«arxiv-2210.12573».tgcrX_eq_gmresIterate_of_posDef`

## Source correspondence

- `method.tex`, lines 61–83 (`\label{alg:tgcr}`) and `supplement.tex`, lines 251–294
  (`\label{alg:gcr}`, `\label{thm:shortTGCR}`): `isLeast_linearResidual_of_krylov_orthog`,
  `krylov_orthog_iter_succ`, `tgcrX_eq_gcrX_of_le`, `tgcrR_eq_gcrR_of_le`.
- `supplement.tex`, lines 499–516 (`\label{thm:tgcr}`): `span_tgcrP_eq_krylovSubspace`,
  `orthonormal_toEuclideanLin_tgcrP`, `inner_toEuclideanLin_tgcrP_eq_ite`,
  `tgcrX_sub_mem_krylovSubspace`, `tgcrX_isLeast_linearResidual_of_le`,
  `tgcrX_eq_gmresIterate_of_le`.
- `method.tex`, lines 141–152 (`\label{thm:m1}`) and `supplement.tex`, lines 296–337
  (`\label{thm:appendTGCR}`): `tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm`,
  `tgcrV_ne_zero_and_tgcrAlpha_ne_zero_of_posDef`, `tgcrX_eq_gmresIterate_of_posDef`.

## Formalization notes

- In `method.tex` `\label{alg:tgcr}` line 74 (`arXiv:2210.12573v1`), the literal 1-based start
  `i₀ = max(1, j - m + 1)` skips orthogonalization against `v₀`; see
  `tgcrOneBased_not_optimal_counterexample`.
- In `supplement.tex` `\label{thm:tgcr}` line 513 (`arXiv:2210.12573v1`), `x_j` at step `j ≤ m`
  minimizes `‖b - A x‖` over `x₀ + K_j(A, r₀)` rather than `x₀ + K_m(A, r₀)`; see
  `tgcr_km_typo_counterexample` and `tgcrX_isLeast_linearResidual_of_le`.
-/

public section

namespace Papers.arxiv_2210_12573

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Fundamental Invariants and Banded `A^T A`-Orthogonality -/

section MGSLoopHelpers

variable {I : Type*} [Fintype I]

private lemma inner_inv_norm_smul_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r w u : E) :
    ⟪r, ‖w‖⁻¹ • w⟫_ℝ • (‖w‖⁻¹ • u) = (⟪r, w⟫_ℝ / ⟪w, w⟫_ℝ) • u := by
  rw [inner_smul_right, smul_smul, real_inner_self_eq_norm_sq, div_eq_mul_inv, sq, mul_inv]
  congr 1; ring

private lemma inner_eq_zero_of_mem_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {r : E} (h : ∀ v ∈ S, ⟪r, v⟫_ℝ = 0) {w : E} (hw : w ∈ Submodule.span ℝ S) :
    ⟪r, w⟫_ℝ = 0 := by
  induction hw using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul _ _ _ h1 => rw [inner_smul_right, h1, mul_zero]

private lemma norm_smul_inv_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases h : v = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private lemma tgcrMGSLoop_congr_aux (p₁ p₂ v₁ v₂ w₁ w₂ : ℕ → EuclideanSpace ℝ I) (i₀ cnt : ℕ)
    (hp : ∀ i, i₀ ≤ i → i < i₀ + cnt → p₁ i = p₂ i)
    (hv : ∀ i, i₀ ≤ i → i < i₀ + cnt → v₁ i = v₂ i)
    (hw : ∀ i, i₀ ≤ i → i < i₀ + cnt → w₁ i = w₂ i)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    tgcrMGSLoop p₁ v₁ w₁ i₀ cnt pv = tgcrMGSLoop p₂ v₂ w₂ i₀ cnt pv := by
  induction cnt with
  | zero => rfl
  | succ cnt ih =>
    simp only [tgcrMGSLoop_succ,
      ih (fun i h1 h2 ↦ hp i h1 (by omega)) (fun i h1 h2 ↦ hv i h1 (by omega))
        (fun i h1 h2 ↦ hw i h1 (by omega)),
      hp (i₀ + cnt) (by omega) (by omega), hv (i₀ + cnt) (by omega) (by omega),
      hw (i₀ + cnt) (by omega) (by omega)]

private lemma tgcrMGSLoop_snd_eq (f : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (pHist vHist wHist : ℕ → EuclideanSpace ℝ I) (i₀ cnt : ℕ)
    (hv : ∀ i, i₀ ≤ i → i < i₀ + cnt → vHist i = f (pHist i))
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) (hpv : pv.2 = f pv.1) :
    (tgcrMGSLoop pHist vHist wHist i₀ cnt pv).2 =
      f (tgcrMGSLoop pHist vHist wHist i₀ cnt pv).1 := by
  induction cnt with
  | zero => exact hpv
  | succ cnt ih =>
    simp only [tgcrMGSLoop_succ, map_sub, map_smul, ih (fun i h1 h2 ↦ hv i h1 (by omega)),
      hv (i₀ + cnt) (by omega) (by omega)]

private lemma tgcrMGSLoop_eq_cgs (pHist vHist : ℕ → EuclideanSpace ℝ I) (i₀ cnt : ℕ)
    (horth : ∀ u v, i₀ ≤ u → u < i₀ + cnt → i₀ ≤ v → v < i₀ + cnt → u ≠ v →
      ⟪vHist u, vHist v⟫_ℝ = 0)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    tgcrMGSLoop pHist vHist vHist i₀ cnt pv =
      (pv.1 - ∑ k ∈ Finset.range cnt, ⟪pv.2, vHist (i₀ + k)⟫_ℝ • pHist (i₀ + k),
       pv.2 - ∑ k ∈ Finset.range cnt, ⟪pv.2, vHist (i₀ + k)⟫_ℝ • vHist (i₀ + k)) := by
  induction cnt with
  | zero => simp
  | succ cnt ih =>
    have hprev := ih (fun u v hu1 hu2 hv1 hv2 huv ↦ horth u v hu1 (by omega) hv1 (by omega) huv)
    have hβ : ⟪(tgcrMGSLoop pHist vHist vHist i₀ cnt pv).2, vHist (i₀ + cnt)⟫_ℝ =
        ⟪pv.2, vHist (i₀ + cnt)⟫_ℝ := by
      rw [hprev, inner_sub_left, sum_inner, Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [inner_smul_left, RCLike.conj_to_real,
          horth (i₀ + k) (i₀ + cnt) (by omega) (by omega) (by omega) (by omega) (by omega),
          mul_zero], sub_zero]
    rw [tgcrMGSLoop_succ]; dsimp only; rw [hβ, hprev]
    ext1 <;> simp only [Finset.sum_range_succ, sub_add_eq_sub_sub]

private lemma inner_tgcrMGSLoop_snd_eq_zero (pHist vHist : ℕ → EuclideanSpace ℝ I) (i₀ cnt : ℕ)
    (hunit : ∀ k, i₀ ≤ k → k < i₀ + cnt → vHist k = 0 ∨ ‖vHist k‖ = 1)
    (horth : ∀ u v, i₀ ≤ u → u < i₀ + cnt → i₀ ≤ v → v < i₀ + cnt → u ≠ v →
      ⟪vHist u, vHist v⟫_ℝ = 0)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) {i : ℕ} (hi1 : i₀ ≤ i) (hi2 : i < i₀ + cnt) :
    ⟪(tgcrMGSLoop pHist vHist vHist i₀ cnt pv).2, vHist i⟫_ℝ = 0 := by
  rw [tgcrMGSLoop_eq_cgs pHist vHist i₀ cnt horth pv, inner_sub_left, sum_inner,
    Finset.sum_eq_single (i - i₀)]
  · rw [show i₀ + (i - i₀) = i by omega, inner_smul_left, RCLike.conj_to_real]
    rcases hunit i hi1 hi2 with hv0 | hv1
    · simp [hv0]
    · rw [real_inner_self_eq_norm_sq, hv1]; ring
  · intro k hk hne; rw [Finset.mem_range] at hk
    rw [inner_smul_left, RCLike.conj_to_real,
      horth (i₀ + k) i (by omega) (by omega) hi1 hi2 (by omega), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private lemma tgcrMGSLoop_fst_sub_mem_span (pHist vHist wHist : ℕ → EuclideanSpace ℝ I)
    (i₀ cnt : ℕ) (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    pv.1 - (tgcrMGSLoop pHist vHist wHist i₀ cnt pv).1 ∈
      Submodule.span ℝ (pHist '' Set.Iio (i₀ + cnt)) := by
  induction cnt with
  | zero => simp
  | succ cnt ih =>
    rw [tgcrMGSLoop_succ]; dsimp only
    have hprev := Submodule.span_mono
      (Set.image_mono (Set.Iio_subset_Iio (by omega : i₀ + cnt ≤ i₀ + (cnt + 1)))) ih
    have hcur : pHist (i₀ + cnt) ∈ Submodule.span ℝ (pHist '' Set.Iio (i₀ + (cnt + 1))) :=
      Submodule.subset_span ⟨i₀ + cnt, Set.mem_Iio.mpr (by omega), rfl⟩
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact Submodule.add_mem _ hprev (Submodule.smul_mem _ _ hcur)

end MGSLoopHelpers

section FundamentalInvariants

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Image-direction invariant of `TGCR(m)`: `v_j = A p_j` for every iteration `j`. -/
theorem tgcrV_eq_toEuclideanLin_tgcrP (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrV A b x₀ m j = A.toEuclideanLin (tgcrP A b x₀ m j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [tgcrV_zero, tgcrP_zero, map_smul]
    | succ j =>
      rw [tgcrV_succ, tgcrP_succ, map_smul]; congr 1; rw [tgcrPreVec_def]
      exact tgcrMGSLoop_snd_eq A.toEuclideanLin (tgcrP A b x₀ m) (tgcrV A b x₀ m)
        (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i)) ((j + 1) - m) ((j + 1) - ((j + 1) - m))
        (fun i _ hi2 ↦ ih i (by omega))
        (tgcrR A b x₀ m (j + 1), A.toEuclideanLin (tgcrR A b x₀ m (j + 1))) rfl

/-- Exact linear-residual invariant of `TGCR(m)`: `r_j = b - A x_j` for every iteration `j`. -/
theorem tgcrR_eq_linearResidual (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrR A b x₀ m j = A.linearResidual b (tgcrX A b x₀ m j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tgcrR_succ, ih, tgcrX_succ, Matrix.linearResidual_def, Matrix.linearResidual_def,
      map_add, map_smul, ← tgcrV_eq_toEuclideanLin_tgcrP]; abel

/-- Unit-norm property of the initial image direction `v_0` when `A r_0 ≠ 0`. -/
theorem norm_tgcrV_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ)
    (h : A.toEuclideanLin (A.linearResidual b x₀) ≠ 0) :
    ‖tgcrV A b x₀ m 0‖ = 1 := by
  rw [tgcrV_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Unit-norm property of `v_{j+1}` when the pre-normalized MGS image vector is nonzero. -/
theorem norm_tgcrV_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (h : (tgcrPreVec A b x₀ m j).2 ≠ 0) :
    ‖tgcrV A b x₀ m (j + 1)‖ = 1 := by
  rw [tgcrV_succ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Every nonzero image direction `v_j` of `TGCR(m)` has unit Euclidean norm. -/
theorem norm_tgcrV_eq_one_of_ne_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (hv : tgcrV A b x₀ m j ≠ 0) :
    ‖tgcrV A b x₀ m j‖ = 1 := by
  cases j with
  | zero => exact norm_tgcrV_zero A b x₀ m fun h0 ↦ hv (by rw [tgcrV_zero, h0, smul_zero])
  | succ j => exact norm_tgcrV_succ A b x₀ m j fun h0 ↦ hv (by rw [tgcrV_succ, h0, smul_zero])

private lemma tgcrV_eq_zero_or_norm_eq_one (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (m j : ℕ) : tgcrV A b x₀ m j = 0 ∨ ‖tgcrV A b x₀ m j‖ = 1 :=
  (eq_or_ne (tgcrV A b x₀ m j) 0).imp_right (norm_tgcrV_eq_one_of_ne_zero A b x₀ m j)

/-- Rewriting `tgcrPreVec` with the normalized image history `tgcrV` in the Modified Gram–Schmidt
inner products. -/
theorem tgcrPreVec_eq_mgs_v (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrPreVec A b x₀ m j =
      tgcrMGSLoop (tgcrP A b x₀ m) (tgcrV A b x₀ m) (tgcrV A b x₀ m)
        ((j + 1) - m) ((j + 1) - ((j + 1) - m))
        (tgcrR A b x₀ m (j + 1), A.toEuclideanLin (tgcrR A b x₀ m (j + 1))) := by
  rw [tgcrPreVec_def]; dsimp only
  exact tgcrMGSLoop_congr_aux _ _ _ _ _ _ _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun i _ _ ↦ (tgcrV_eq_toEuclideanLin_tgcrP A b x₀ m i).symm) _

/-- Unconditional banded `A^T A`-orthogonality of `TGCR(m)`: distinct search directions `p_i` and
`p_j` with `Nat.dist i j ≤ m` satisfy `⟪A p_i, A p_j⟫_ℝ = 0`. -/
theorem inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (m : ℕ) {i j : ℕ} (hij : i ≠ j) (hd : Nat.dist i j ≤ m) :
    ⟪A.toEuclideanLin (tgcrP A b x₀ m i), A.toEuclideanLin (tgcrP A b x₀ m j)⟫_ℝ = 0 := by
  suffices hmain : ∀ N : ℕ, ∀ a < N, N - a ≤ m →
      ⟪tgcrV A b x₀ m N, tgcrV A b x₀ m a⟫_ℝ = 0 by
    rw [← tgcrV_eq_toEuclideanLin_tgcrP, ← tgcrV_eq_toEuclideanLin_tgcrP]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [real_inner_comm]
      exact hmain j i hlt (by rwa [Nat.dist_eq_sub_of_le hlt.le] at hd)
    · exact hmain i j hgt (by rwa [Nat.dist_comm, Nat.dist_eq_sub_of_le hgt.le] at hd)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => intro a ha; omega
    | succ k =>
      intro a ha hle
      rw [tgcrV_succ, inner_smul_left, RCLike.conj_to_real, tgcrPreVec_eq_mgs_v]
      have horth := inner_tgcrMGSLoop_snd_eq_zero (tgcrP A b x₀ m) (tgcrV A b x₀ m)
        ((k + 1) - m) ((k + 1) - ((k + 1) - m))
        (fun l _ _ ↦ tgcrV_eq_zero_or_norm_eq_one A b x₀ m l)
        (fun u v hu1 hu2 hv1 hv2 huv ↦ by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · rw [real_inner_comm]; exact ih v (by omega) u hlt (by omega)
          · exact ih u (by omega) v hgt (by omega))
        (tgcrR A b x₀ m (k + 1), A.toEuclideanLin (tgcrR A b x₀ m (k + 1))) (i := a)
        (by omega) (by omega)
      rw [horth, mul_zero]

end FundamentalInvariants

/-! ### 2. Krylov Minimal-Residual Optimality and Full `GCR` Equivalence -/

section KrylovLeastSquaresAndGCR

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Minimal-residual optimality over `x₀ + K_n(A, r₀)` along any `A^T A`-orthogonal basis of
`K_n(A, r₀)`. -/
theorem isLeast_linearResidual_of_krylov_orthog (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {n : ℕ} (p : Fin n → EuclideanSpace ℝ I)
    (hspan : Submodule.span ℝ (Set.range p) =
      Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) n)
    (horth : Pairwise fun i j : Fin n ↦
      ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p j)⟫_ℝ = 0) :
    let r₀ := A.linearResidual b x₀
    let xN := x₀ + ∑ i : Fin n,
      (⟪r₀, A.toEuclideanLin (p i)⟫_ℝ /
        ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p i)⟫_ℝ) • p i
    IsLeast {t : ℝ | ∃ x : EuclideanSpace ℝ I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ n ∧
      t = ‖A.linearResidual b x‖} ‖A.linearResidual b xN‖ := by
  intro r₀ xN
  have hxN_mem : xN - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ n := by
    rw [← hspan, show xN - x₀ = ∑ i : Fin n,
      (⟪r₀, A.toEuclideanLin (p i)⟫_ℝ /
        ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p i)⟫_ℝ) • p i by simp [xN]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrN_orth_p : ∀ j : Fin n, ⟪A.linearResidual b xN, A.toEuclideanLin (p j)⟫_ℝ = 0 := by
    intro j
    rw [show A.linearResidual b xN = r₀ - ∑ i : Fin n, (⟪r₀, A.toEuclideanLin (p i)⟫_ℝ /
        ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p i)⟫_ℝ) • A.toEuclideanLin (p i) by
          simp only [xN, r₀, Matrix.linearResidual_def, map_add, map_sum, map_smul]; abel,
      inner_sub_left, sum_inner, Finset.sum_eq_single j]
    · rw [inner_smul_left, RCLike.conj_to_real]
      by_cases h0 : A.toEuclideanLin (p j) = 0
      · simp [h0]
      · rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr h0), sub_self]
    · intro i _ hij; rw [inner_smul_left, RCLike.conj_to_real, horth hij, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hrN_orth_span : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ n,
      ⟪A.linearResidual b xN, A.toEuclideanLin w⟫_ℝ = 0 := fun w hw ↦ by
    have hmap := Submodule.mem_map_of_mem (f := A.toEuclideanLin) (hspan ▸ hw)
    rw [Submodule.map_span] at hmap
    exact inner_eq_zero_of_mem_span (by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact hrN_orth_p j) hmap
  refine ⟨⟨xN, hxN_mem, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdiff : x - xN ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ n := by
    rw [show x - xN = (x - x₀) - (xN - x₀) by abel]; exact Submodule.sub_mem _ hx hxN_mem
  have hpyth : ‖A.linearResidual b x‖ ^ 2 =
      ‖A.linearResidual b xN‖ ^ 2 + ‖A.toEuclideanLin (x - xN)‖ ^ 2 := by
    rw [show A.linearResidual b x = A.linearResidual b xN + (-A.toEuclideanLin (x - xN)) by
          simp only [Matrix.linearResidual_def, map_sub]; abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _
        (by rw [inner_neg_right, hrN_orth_span (x - xN) hdiff, neg_zero]), norm_neg]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (A.linearResidual b x))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Progressive one-step recurrence for the `A^T A`-orthogonal Krylov least-squares iterate. -/
theorem krylov_orthog_iter_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {k : ℕ}
    (p : Fin (k + 1) → EuclideanSpace ℝ I)
    (horth : Pairwise fun i j : Fin (k + 1) ↦
      ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p j)⟫_ℝ = 0) :
    let r₀ := A.linearResidual b x₀
    let xK := x₀ + ∑ i : Fin k,
      (⟪r₀, A.toEuclideanLin (p i.castSucc)⟫_ℝ /
        ⟪A.toEuclideanLin (p i.castSucc), A.toEuclideanLin (p i.castSucc)⟫_ℝ) • p i.castSucc
    x₀ + ∑ i : Fin (k + 1),
      (⟪r₀, A.toEuclideanLin (p i)⟫_ℝ /
        ⟪A.toEuclideanLin (p i), A.toEuclideanLin (p i)⟫_ℝ) • p i =
      xK + (⟪A.linearResidual b xK, A.toEuclideanLin (p (Fin.last k))⟫_ℝ /
        ⟪A.toEuclideanLin (p (Fin.last k)), A.toEuclideanLin (p (Fin.last k))⟫_ℝ) •
          p (Fin.last k) := by
  intro r₀ xK
  have hinner : ⟪A.linearResidual b xK, A.toEuclideanLin (p (Fin.last k))⟫_ℝ =
      ⟪r₀, A.toEuclideanLin (p (Fin.last k))⟫_ℝ := by
    rw [show A.linearResidual b xK = r₀ - ∑ i : Fin k,
        (⟪r₀, A.toEuclideanLin (p i.castSucc)⟫_ℝ /
          ⟪A.toEuclideanLin (p i.castSucc), A.toEuclideanLin (p i.castSucc)⟫_ℝ) •
            A.toEuclideanLin (p i.castSucc) by
          simp only [xK, r₀, Matrix.linearResidual_def, map_add, map_sum, map_smul]; abel,
      inner_sub_left, sum_inner, Finset.sum_eq_zero fun i _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, horth (Fin.castSucc_lt_last i).ne, mul_zero],
      sub_zero]
  rw [Fin.sum_univ_castSucc, ← add_assoc, hinner]

private lemma gcrHistory_p_eq_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {k j : ℕ}
    (hkj : k ≤ j) : (gcrHistory A b x₀ j).p k = gcrP A b x₀ k := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    change (if k = j + 1 then _ else (gcrHistory A b x₀ j).p k) = gcrP A b x₀ k
    split_ifs with h
    · omega
    · exact ih

private lemma tgcr_eq_gcr_invariant (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    ∀ j ≤ m,
      tgcrX A b x₀ m j = gcrX A b x₀ j ∧ tgcrR A b x₀ m j = gcrR A b x₀ j ∧
      tgcrP A b x₀ m j = ‖A.toEuclideanLin (gcrP A b x₀ j)‖⁻¹ • gcrP A b x₀ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm
    cases j with
    | zero =>
      have hp0 : gcrP A b x₀ 0 = A.linearResidual b x₀ := by
        change (if (0 : ℕ) = 0 then A.linearResidual b x₀ else 0) = _; simp only [↓reduceIte]
      exact ⟨rfl, rfl, by rw [tgcrP_zero, hp0]⟩
    | succ j =>
      obtain ⟨hxj, hrj, hpj⟩ := ih j (by omega) (by omega)
      have hvj : tgcrV A b x₀ m j =
          ‖A.toEuclideanLin (gcrP A b x₀ j)‖⁻¹ • A.toEuclideanLin (gcrP A b x₀ j) := by
        rw [tgcrV_eq_toEuclideanLin_tgcrP, hpj, map_smul]
      have hx_succ : tgcrX A b x₀ m (j + 1) = gcrX A b x₀ (j + 1) := by
        change tgcrX A b x₀ m j + ⟪tgcrR A b x₀ m j, tgcrV A b x₀ m j⟫_ℝ • tgcrP A b x₀ m j =
          gcrX A b x₀ j + (⟪gcrR A b x₀ j, A.toEuclideanLin (gcrP A b x₀ j)⟫_ℝ /
            ⟪A.toEuclideanLin (gcrP A b x₀ j), A.toEuclideanLin (gcrP A b x₀ j)⟫_ℝ) •
              gcrP A b x₀ j
        rw [hxj, hrj, hpj, hvj, inner_inv_norm_smul_smul]
      have hr_succ : tgcrR A b x₀ m (j + 1) = gcrR A b x₀ (j + 1) := by
        change tgcrR A b x₀ m j - ⟪tgcrR A b x₀ m j, tgcrV A b x₀ m j⟫_ℝ • tgcrV A b x₀ m j =
          gcrR A b x₀ j - (⟪gcrR A b x₀ j, A.toEuclideanLin (gcrP A b x₀ j)⟫_ℝ /
            ⟪A.toEuclideanLin (gcrP A b x₀ j), A.toEuclideanLin (gcrP A b x₀ j)⟫_ℝ) •
              A.toEuclideanLin (gcrP A b x₀ j)
        rw [hrj, hvj, inner_inv_norm_smul_smul]
      have hpre : (tgcrPreVec A b x₀ m j).1 = gcrP A b x₀ (j + 1) := by
        rw [tgcrPreVec_eq_mgs_v, Nat.sub_eq_zero_of_le hjm, Nat.sub_zero,
          tgcrMGSLoop_eq_cgs _ _ 0 (j + 1) (fun u v _ hu _ hv huv ↦ by
            rw [tgcrV_eq_toEuclideanLin_tgcrP, tgcrV_eq_toEuclideanLin_tgcrP]
            exact inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m huv
              (by simp only [Nat.dist]; omega))]
        dsimp only; rw [hr_succ]
        have hgp : gcrP A b x₀ (j + 1) = gcrR A b x₀ (j + 1) - ∑ i ∈ Finset.range (j + 1),
            (⟪A.toEuclideanLin (gcrR A b x₀ (j + 1)),
                A.toEuclideanLin ((gcrHistory A b x₀ j).p i)⟫_ℝ /
              ⟪A.toEuclideanLin ((gcrHistory A b x₀ j).p i),
                A.toEuclideanLin ((gcrHistory A b x₀ j).p i)⟫_ℝ) • (gcrHistory A b x₀ j).p i := by
          change (if j + 1 = j + 1 then _ else _) = _; simp only [↓reduceIte]; rfl
        rw [hgp]; congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        obtain ⟨-, -, hpk⟩ := ih k (by omega) (by omega)
        have hvk : tgcrV A b x₀ m k =
            ‖A.toEuclideanLin (gcrP A b x₀ k)‖⁻¹ • A.toEuclideanLin (gcrP A b x₀ k) := by
          rw [tgcrV_eq_toEuclideanLin_tgcrP, hpk, map_smul]
        rw [zero_add, hpk, hvk, inner_inv_norm_smul_smul,
          gcrHistory_p_eq_of_le A b x₀ (k := k) (by omega)]
      have hpre2 : (tgcrPreVec A b x₀ m j).2 = A.toEuclideanLin (gcrP A b x₀ (j + 1)) := by
        rw [← hpre, tgcrPreVec_def]
        exact tgcrMGSLoop_snd_eq A.toEuclideanLin _ _ _ _ _
          (fun i _ _ ↦ tgcrV_eq_toEuclideanLin_tgcrP A b x₀ m i) _ rfl
      exact ⟨hx_succ, hr_succ, by rw [tgcrP_succ, hpre, hpre2]⟩

/-- Exact iterate equivalence between full unnormalized `GCR` and `TGCR(m)` for all `j ≤ m`. -/
theorem tgcrX_eq_gcrX_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {m j : ℕ}
    (hjm : j ≤ m) :
    gcrX A b x₀ j = tgcrX A b x₀ m j :=
  (tgcr_eq_gcr_invariant A b x₀ m j hjm).1.symm

/-- Exact residual equivalence between full unnormalized `GCR` and `TGCR(m)` for all `j ≤ m`. -/
theorem tgcrR_eq_gcrR_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {m j : ℕ}
    (hjm : j ≤ m) :
    tgcrR A b x₀ m j = gcrR A b x₀ j :=
  (tgcr_eq_gcr_invariant A b x₀ m j hjm).2.1

end KrylovLeastSquaresAndGCR

/-! ### 3. Truncated `GCR` Optimality and Source-Discrepancy Counterexamples -/

section TruncatedGCROptimality

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma tgcr_mem_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    ∀ t : ℕ,
      tgcrR A b x₀ m t ∈
        Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) (t + 1) ∧
      tgcrP A b x₀ m t ∈
        Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) (t + 1) := by
  let r₀ := A.linearResidual b x₀
  have hmap_le : ∀ k : ℕ,
      (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin ≤
        Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) := by
    intro k; rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    change A.toEuclideanLin ((A.toEuclideanLin ^ s) r₀) ∈ _
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
    exact Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin r₀
      (Nat.succ_lt_succ (Set.mem_Iio.mp hs))
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hr0 : r₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ 1 :=
        Module.End.mem_krylovSubspace_self le_rfl
      exact ⟨hr0, by rw [tgcrP_zero]; exact Submodule.smul_mem _ _ hr0⟩
    | succ t =>
      obtain ⟨hrt, hpt⟩ := ih t (by omega)
      have hrt1 : tgcrR A b x₀ m (t + 1) ∈
          Module.End.krylovSubspace A.toEuclideanLin r₀ (t + 2) := by
        rw [tgcrR_succ, tgcrV_eq_toEuclideanLin_tgcrP]
        exact Submodule.sub_mem _ (Module.End.krylovSubspace_mono _ _ (by omega) hrt)
          (Submodule.smul_mem _ _ (hmap_le (t + 1) (Submodule.mem_map_of_mem hpt)))
      have hspan_le : Submodule.span ℝ (tgcrP A b x₀ m '' Set.Iio (t + 1)) ≤
          Module.End.krylovSubspace A.toEuclideanLin r₀ (t + 2) := by
        rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
        exact Module.End.krylovSubspace_mono _ _ (by rw [Set.mem_Iio] at hi; omega)
          (ih i (Set.mem_Iio.mp hi)).2
      have hdiff := tgcrMGSLoop_fst_sub_mem_span (tgcrP A b x₀ m) (tgcrV A b x₀ m)
        (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i)) ((t + 1) - m) ((t + 1) - ((t + 1) - m))
        (tgcrR A b x₀ m (t + 1), A.toEuclideanLin (tgcrR A b x₀ m (t + 1)))
      rw [show ((t + 1) - m) + ((t + 1) - ((t + 1) - m)) = t + 1 by omega] at hdiff
      have hpre1 : (tgcrPreVec A b x₀ m t).1 ∈
          Module.End.krylovSubspace A.toEuclideanLin r₀ (t + 2) := by
        rw [show (tgcrPreVec A b x₀ m t).1 =
            tgcrR A b x₀ m (t + 1) - (tgcrR A b x₀ m (t + 1) - (tgcrPreVec A b x₀ m t).1) by abel]
        exact Submodule.sub_mem _ hrt1 (hspan_le hdiff)
      exact ⟨hrt1, by rw [tgcrP_succ]; exact Submodule.smul_mem _ _ hpre1⟩

private lemma tgcrR_mem_span_tgcrP (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m u : ℕ)
    (hvu : tgcrV A b x₀ m u ≠ 0) :
    tgcrR A b x₀ m u ∈ Submodule.span ℝ (tgcrP A b x₀ m '' Set.Iio (u + 1)) := by
  cases u with
  | zero =>
    have hAr0 : A.toEuclideanLin (A.linearResidual b x₀) ≠ 0 := fun h0 ↦ hvu (by simp [h0])
    rw [show tgcrR A b x₀ m 0 = ‖A.toEuclideanLin (A.linearResidual b x₀)‖ • tgcrP A b x₀ m 0 by
      rw [tgcrP_zero, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hAr0), one_smul]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Set.mem_Iio.mpr (by omega), rfl⟩)
  | succ s =>
    have hpre_ne : (tgcrPreVec A b x₀ m s).2 ≠ 0 := fun h0 ↦ hvu (by rw [tgcrV_succ, h0, smul_zero])
    have hdiff := tgcrMGSLoop_fst_sub_mem_span (tgcrP A b x₀ m) (tgcrV A b x₀ m)
      (fun i ↦ A.toEuclideanLin (tgcrP A b x₀ m i)) ((s + 1) - m) ((s + 1) - ((s + 1) - m))
      (tgcrR A b x₀ m (s + 1), A.toEuclideanLin (tgcrR A b x₀ m (s + 1)))
    rw [show ((s + 1) - m) + ((s + 1) - ((s + 1) - m)) = s + 1 by omega] at hdiff
    have hdiff' := Submodule.span_mono
      (Set.image_mono (Set.Iio_subset_Iio (by omega : s + 1 ≤ s + 2))) hdiff
    rw [show tgcrR A b x₀ m (s + 1) =
        (tgcrR A b x₀ m (s + 1) - (tgcrPreVec A b x₀ m s).1) + (tgcrPreVec A b x₀ m s).1 by abel]
    refine Submodule.add_mem _ hdiff' ?_
    rw [show (tgcrPreVec A b x₀ m s).1 = ‖(tgcrPreVec A b x₀ m s).2‖ • tgcrP A b x₀ m (s + 1) by
      rw [tgcrP_succ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hpre_ne), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s + 1, Set.mem_Iio.mpr (by omega), rfl⟩)

private lemma tgcrAlpha_ne_zero_of_lt_m (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {m i : ℕ}
    (him : i + 1 ≤ m) (hnb : ∀ l ≤ i + 1, tgcrV A b x₀ m l ≠ 0) :
    tgcrAlpha A b x₀ m i ≠ 0 := by
  intro hα
  have hri1 : tgcrR A b x₀ m (i + 1) = tgcrR A b x₀ m i := by
    rw [tgcrR_succ, hα, zero_smul, sub_zero]
  have hAri_mem : A.toEuclideanLin (tgcrR A b x₀ m (i + 1)) ∈
      Submodule.span ℝ (tgcrV A b x₀ m '' Set.Iio (i + 1)) := by
    rw [hri1]
    have hmap := Submodule.mem_map_of_mem (f := A.toEuclideanLin)
      (tgcrR_mem_span_tgcrP A b x₀ m i (hnb i (by omega)))
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, tgcrV_eq_toEuclideanLin_tgcrP A b x₀ m l⟩
  have horth : ∀ u v, 0 ≤ u → u < 0 + (i + 1) → 0 ≤ v → v < 0 + (i + 1) → u ≠ v →
      ⟪tgcrV A b x₀ m u, tgcrV A b x₀ m v⟫_ℝ = 0 := fun u v _ hu _ hv huv ↦ by
    rw [tgcrV_eq_toEuclideanLin_tgcrP, tgcrV_eq_toEuclideanLin_tgcrP]
    exact inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m huv
      (by simp only [Nat.dist]; omega)
  have hproj : ∀ w ∈ Submodule.span ℝ (tgcrV A b x₀ m '' Set.Iio (i + 1)),
      w - ∑ l ∈ Finset.range (i + 1), ⟪w, tgcrV A b x₀ m l⟫_ℝ • tgcrV A b x₀ m l = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨l, hl, rfl⟩; rw [Set.mem_Iio] at hl
      rw [Finset.sum_eq_single l]
      · rw [real_inner_self_eq_norm_sq,
          norm_tgcrV_eq_one_of_ne_zero A b x₀ m l (hnb l (by omega)), one_pow, one_smul, sub_self]
      · intro r hr hrl; rw [Finset.mem_range] at hr
        rw [horth l r (by omega) (by omega) (by omega) (by omega) hrl.symm, zero_smul]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hl))
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [inner_add_left, add_smul, Finset.sum_add_distrib]
      rw [show (u + v) - ((∑ l ∈ Finset.range (i + 1),
            ⟪u, tgcrV A b x₀ m l⟫_ℝ • tgcrV A b x₀ m l) +
          (∑ l ∈ Finset.range (i + 1), ⟪v, tgcrV A b x₀ m l⟫_ℝ • tgcrV A b x₀ m l)) =
          (u - ∑ l ∈ Finset.range (i + 1), ⟪u, tgcrV A b x₀ m l⟫_ℝ • tgcrV A b x₀ m l) +
          (v - ∑ l ∈ Finset.range (i + 1), ⟪v, tgcrV A b x₀ m l⟫_ℝ • tgcrV A b x₀ m l) by abel,
        hu, hv, add_zero]
    | smul c u _ hu =>
      simp only [inner_smul_left, RCLike.conj_to_real, mul_smul, ← Finset.smul_sum, ← smul_sub,
        hu, smul_zero]
  have hpre2_zero : (tgcrPreVec A b x₀ m i).2 = 0 := by
    rw [tgcrPreVec_eq_mgs_v, Nat.sub_eq_zero_of_le him, Nat.sub_zero,
      tgcrMGSLoop_eq_cgs _ _ 0 (i + 1) horth]
    simpa only [zero_add] using hproj _ hAri_mem
  exact hnb (i + 1) le_rfl (by rw [tgcrV_succ, hpre2_zero, smul_zero])

/-- Krylov-span equality for `TGCR(m)`: under non-breakdown up to `k ≤ m`, the search directions
`p_0, ..., p_{k-1}` span `K_k(A, r₀)`. -/
theorem span_tgcrP_eq_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {m k : ℕ}
    (hkm : k ≤ m) (hnb : ∀ i < k, tgcrV A b x₀ m i ≠ 0) :
    Submodule.span ℝ (tgcrP A b x₀ m '' Set.Iio k) =
      Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_Iio] at hi
    exact Module.End.krylovSubspace_mono _ _ (by omega) (tgcr_mem_krylovSubspace A b x₀ m i).2
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩
      rw [Set.mem_Iio] at hs; dsimp only
      cases s with
      | zero =>
        rw [pow_zero, one_apply_eq_self]
        exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))
          (tgcrR_mem_span_tgcrP A b x₀ m 0 (hnb 0 (by omega)))
      | succ s =>
        have hprev : (A.toEuclideanLin ^ s) (A.linearResidual b x₀) ∈
            Submodule.span ℝ (tgcrP A b x₀ m '' Set.Iio k) :=
          ih (by omega) (fun i hi ↦ hnb i (by omega))
            (Module.End.pow_apply_mem_krylovSubspace _ _ (by omega))
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        have hmap := Submodule.mem_map_of_mem (f := A.toEuclideanLin) hprev
        rw [Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; rw [Set.mem_Iio] at hi
        have hα : tgcrAlpha A b x₀ m i ≠ 0 :=
          tgcrAlpha_ne_zero_of_lt_m A b x₀ (i := i) (by omega) (fun l hl ↦ hnb l (by omega))
        rw [show A.toEuclideanLin (tgcrP A b x₀ m i) =
            (tgcrAlpha A b x₀ m i)⁻¹ • (tgcrR A b x₀ m i - tgcrR A b x₀ m (i + 1)) by
          rw [← tgcrV_eq_toEuclideanLin_tgcrP, tgcrR_succ, sub_sub_cancel, smul_smul,
            inv_mul_cancel₀ hα, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))
            (tgcrR_mem_span_tgcrP A b x₀ m i (hnb i (by omega))))
          (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))
            (tgcrR_mem_span_tgcrP A b x₀ m (i + 1) (hnb (i + 1) (by omega)))))

/-- Orthonormality of the first `j + 1` image directions `{A p_0, ..., A p_j}` when `j ≤ m` and no
breakdown occurs through step `j`. -/
theorem orthonormal_toEuclideanLin_tgcrP (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {m j : ℕ}
    (hjm : j ≤ m) (hnb : ∀ i ≤ j, tgcrV A b x₀ m i ≠ 0) :
    Orthonormal ℝ (fun i : Fin (j + 1) ↦ A.toEuclideanLin (tgcrP A b x₀ m i.1)) := by
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
  · dsimp only; rw [← tgcrV_eq_toEuclideanLin_tgcrP]
    exact norm_tgcrV_eq_one_of_ne_zero A b x₀ m i.1 (hnb i.1 (Nat.lt_succ_iff.mp i.isLt))
  · exact inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m (Fin.val_ne_of_ne hne)
      (by simp only [Nat.dist]; omega)

/-- Kronecker-delta `A^T A`-orthonormality within the truncation band `Nat.dist i j ≤ m`. -/
theorem inner_toEuclideanLin_tgcrP_eq_ite (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {m i j : ℕ}
    (hd : Nat.dist i j ≤ m) (hvi : tgcrV A b x₀ m i ≠ 0) :
    ⟪A.toEuclideanLin (tgcrP A b x₀ m i), A.toEuclideanLin (tgcrP A b x₀ m j)⟫_ℝ =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [← tgcrV_eq_toEuclideanLin_tgcrP, real_inner_self_eq_norm_sq,
      norm_tgcrV_eq_one_of_ne_zero A b x₀ m i hvi, one_pow]
  · exact inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m h hd

/-- Krylov-subspace membership of the `TGCR(m)` step displacement `x_j - x₀` at every iteration
`j`. -/
theorem tgcrX_sub_mem_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrX A b x₀ m j - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) j := by
  have hsum_x : tgcrX A b x₀ m j = x₀ + ∑ i ∈ Finset.range j,
      tgcrAlpha A b x₀ m i • tgcrP A b x₀ m i := by
    induction j with
    | zero => simp
    | succ t ih => rw [tgcrX_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [hsum_x, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Module.End.krylovSubspace_mono _ _ (by rw [Finset.mem_range] at hi; omega)
      (tgcr_mem_krylovSubspace A b x₀ m i).2)

private lemma tgcrR_orthog_map_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {m j : ℕ} (hjm : j ≤ m) (hnb : ∀ i < j, tgcrV A b x₀ m i ≠ 0) :
    ∀ w ∈ (Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) j).map
      A.toEuclideanLin, ⟪tgcrR A b x₀ m j, w⟫_ℝ = 0 := by
  let r₀ := A.linearResidual b x₀
  have hsum_r : ∀ t ≤ j, tgcrR A b x₀ m t = r₀ - ∑ i ∈ Finset.range t,
      tgcrAlpha A b x₀ m i • tgcrV A b x₀ m i := by
    intro t; induction t with
    | zero => intro _; simp [r₀]
    | succ t ih =>
      intro ht; rw [tgcrR_succ, ih (by omega), Finset.sum_range_succ, sub_add_eq_sub_sub]
  have hα_eq : ∀ i < j, tgcrAlpha A b x₀ m i = ⟪r₀, tgcrV A b x₀ m i⟫_ℝ := fun i hi ↦ by
    rw [tgcrAlpha_def, hsum_r i (by omega), inner_sub_left, sum_inner,
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_range] at hl
        rw [inner_smul_left, RCLike.conj_to_real, tgcrV_eq_toEuclideanLin_tgcrP,
          tgcrV_eq_toEuclideanLin_tgcrP, inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m
            (by omega) (by simp only [Nat.dist]; omega), mul_zero], sub_zero]
  have hrj_orth_v : ∀ i < j, ⟪tgcrR A b x₀ m j, tgcrV A b x₀ m i⟫_ℝ = 0 := fun i hi ↦ by
    rw [hsum_r j le_rfl, inner_sub_left, sum_inner, Finset.sum_eq_single i]
    · rw [inner_smul_left, RCLike.conj_to_real, hα_eq i hi, real_inner_self_eq_norm_sq,
        norm_tgcrV_eq_one_of_ne_zero A b x₀ m i (hnb i hi), one_pow, mul_one, sub_self]
    · intro l hl hli; rw [Finset.mem_range] at hl
      rw [inner_smul_left, RCLike.conj_to_real, tgcrV_eq_toEuclideanLin_tgcrP,
        tgcrV_eq_toEuclideanLin_tgcrP, inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m hli
          (by simp only [Nat.dist]; omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hi))
  rintro w ⟨u, hu, rfl⟩
  have hmap := Submodule.mem_map_of_mem (f := A.toEuclideanLin)
    (by rwa [← span_tgcrP_eq_krylovSubspace A b x₀ hjm hnb] at hu)
  rw [Submodule.map_span] at hmap
  exact inner_eq_zero_of_mem_span (by
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; rw [← tgcrV_eq_toEuclideanLin_tgcrP]; exact hrj_orth_v i hi)
    hmap

/-- Minimal-residual optimality of `TGCR(m)` at step `j ≤ m` under non-breakdown, without
requiring invertibility of `A`. -/
theorem tgcrX_isLeast_linearResidual_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {m j : ℕ} (hjm : j ≤ m) (hnb : ∀ i < j, tgcrV A b x₀ m i ≠ 0) :
    IsLeast {t : ℝ | ∃ x : EuclideanSpace ℝ I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) j ∧
      t = ‖b - A.toEuclideanLin x‖} ‖b - A.toEuclideanLin (tgcrX A b x₀ m j)‖ := by
  refine ⟨⟨tgcrX A b x₀ m j, tgcrX_sub_mem_krylovSubspace A b x₀ m j, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdiff : tgcrX A b x₀ m j - x ∈
      Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) j := by
    rw [show tgcrX A b x₀ m j - x = (tgcrX A b x₀ m j - x₀) - (x - x₀) by abel]
    exact Submodule.sub_mem _ (tgcrX_sub_mem_krylovSubspace A b x₀ m j) hx
  have horth : ⟪b - A.toEuclideanLin (tgcrX A b x₀ m j),
      A.toEuclideanLin (tgcrX A b x₀ m j - x)⟫_ℝ = 0 := by
    rw [← Matrix.linearResidual_def, ← tgcrR_eq_linearResidual]
    exact tgcrR_orthog_map_krylovSubspace A b x₀ hjm hnb _ (Submodule.mem_map_of_mem hdiff)
  have hpyth : ‖b - A.toEuclideanLin x‖ ^ 2 =
      ‖b - A.toEuclideanLin (tgcrX A b x₀ m j)‖ ^ 2 +
        ‖A.toEuclideanLin (tgcrX A b x₀ m j - x)‖ ^ 2 := by
    rw [show b - A.toEuclideanLin x =
          (b - A.toEuclideanLin (tgcrX A b x₀ m j)) +
            A.toEuclideanLin (tgcrX A b x₀ m j - x) by rw [map_sub]; abel,
      norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [norm_nonneg (b - A.toEuclideanLin x),
    sq_nonneg ‖A.toEuclideanLin (tgcrX A b x₀ m j - x)‖]

/-- GMRES iterate equivalence of `TGCR(m)` at step `j ≤ m` under non-breakdown and nonsingularity
of `A`. -/
theorem tgcrX_eq_gmresIterate_of_le {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ I) {m j : ℕ} (hjm : j ≤ m)
    (hnb : ∀ i < j, tgcrV A b x₀ m i ≠ 0) :
    tgcrX A b x₀ m j = A.gmresIterate b x₀ j := by
  let r₀ := b - A.toEuclideanLin x₀
  have hr₀_eq : A.linearResidual b x₀ = r₀ := Matrix.linearResidual_def A b x₀
  let W := (Module.End.krylovSubspace A.toEuclideanLin r₀ j).map A.toEuclideanLin
  have hx_mem : tgcrX A b x₀ m j - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ j := by
    rw [← hr₀_eq]; exact tgcrX_sub_mem_krylovSubspace A b x₀ m j
  have hrj_orth_W : ∀ w ∈ W, ⟪r₀ - A.toEuclideanLin (tgcrX A b x₀ m j - x₀), w⟫_ℝ = 0 := by
    intro w hw
    rw [show r₀ - A.toEuclideanLin (tgcrX A b x₀ m j - x₀) = tgcrR A b x₀ m j by
      rw [tgcrR_eq_linearResidual, Matrix.linearResidual_def, map_sub]; simp only [r₀]; abel]
    exact tgcrR_orthog_map_krylovSubspace A b x₀ hjm hnb w (by rwa [hr₀_eq])
  have hproj_eq : A.toEuclideanLin (tgcrX A b x₀ m j - x₀) = W.starProjection r₀ := by
    let u := A.toEuclideanLin (tgcrX A b x₀ m j - x₀) - W.starProjection r₀
    have huW : u ∈ W := Submodule.sub_mem W (Submodule.mem_map_of_mem hx_mem)
      (Submodule.starProjection_apply_mem W r₀)
    have hsub := congrArg₂ (· - ·) (Submodule.starProjection_inner_eq_zero r₀ u huW)
      (hrj_orth_W u huW)
    rw [sub_self, ← inner_sub_left] at hsub
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      (by simpa only [u, sub_sub_sub_cancel_left] using hsub))
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv : A⁻¹.toEuclideanLin (A.toEuclideanLin (tgcrX A b x₀ m j - x₀)) =
      tgcrX A b x₀ m j - x₀ := WithLp.ofLp_injective 2 <| by
    change A⁻¹ *ᵥ (A *ᵥ (tgcrX A b x₀ m j - x₀).ofLp) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  rw [Matrix.gmresIterate_def]
  change tgcrX A b x₀ m j = x₀ + A⁻¹.toEuclideanLin (W.starProjection r₀)
  rw [← hproj_eq, hinv, add_sub_cancel]

/-- Counterexample showing that the literal 1-based start index `i₀ = max(1, j - m + 1)` in
`tgcrHistoryOneBased` omits orthogonalization against `v_0` and fails to reach the exact solution
on `Fin 2` at `j = m = 2`. -/
theorem tgcrOneBased_not_optimal_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsUnit A ∧ (tgcrHistoryOneBased A b 0 2 2).r ≠ 0 ∧
      A.linearResidual b (A.gmresIterate b 0 2) = 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by simp [A, Matrix.det_diagonal, Fin.prod_univ_two])
  have hact (x y : ℝ) : A.toEuclideanLin (WithLp.toLp 2 ![x, y]) = WithLp.toLp 2 ![x, 4 * y] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hinner2 (x₁ y₁ x₂ y₂ : ℝ) :
      ⟪(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![x₂, y₂]⟫_ℝ =
        x₁ * x₂ + y₁ * y₂ := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hr1 : (tgcrHistoryOneBased A b 0 2 1).r = WithLp.toLp 2 ![12 / 17, -3 / 17] := by
    change A.linearResidual b 0 - ⟪A.linearResidual b 0, tgcrV A b 0 2 0⟫_ℝ • tgcrV A b 0 2 0 = _
    rw [tgcrV_zero, Matrix.linearResidual_zero_right, inner_inv_norm_smul_smul, hact, hinner2,
      hinner2]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b] <;> norm_num
  have hv1 : (tgcrHistoryOneBased A b 0 2 1).v 1 =
      ‖A.toEuclideanLin (WithLp.toLp 2 ![12 / 17, -3 / 17])‖⁻¹ •
        A.toEuclideanLin (WithLp.toLp 2 ![12 / 17, -3 / 17]) := by
    let r₁ := (tgcrHistoryOneBased A b 0 2 1).r
    change ‖(tgcrMGSLoop _ _ _ 1 0 (r₁, A.toEuclideanLin r₁)).2‖⁻¹ •
      (tgcrMGSLoop _ _ _ 1 0 (r₁, A.toEuclideanLin r₁)).2 = _
    rw [tgcrMGSLoop_zero]; dsimp only [r₁]; rw [hr1]
  have hr2 : (tgcrHistoryOneBased A b 0 2 2).r = WithLp.toLp 2 ![9 / 34, 9 / 34] := by
    change (tgcrHistoryOneBased A b 0 2 1).r -
      ⟪(tgcrHistoryOneBased A b 0 2 1).r, (tgcrHistoryOneBased A b 0 2 1).v 1⟫_ℝ •
        (tgcrHistoryOneBased A b 0 2 1).v 1 = _
    rw [hr1, hv1, inner_inv_norm_smul_smul, hact, hinner2, hinner2]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hr2_ne : (tgcrHistoryOneBased A b 0 2 2).r ≠ 0 := fun h0 ↦ by
    have hc := congrFun (congrArg WithLp.ofLp (hr2.symm.trans h0)) 0; norm_num at hc
  refine ⟨hA, hr2_ne, ?_⟩
  rw [Matrix.linearResidual_def]
  exact Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 (by simp)

/-- Symmetric positive-definite counterexample on `Fin 2` at `j = 1 < m = 2` showing that
`tgcrX A b 0 2 1` has strictly positive residual norm and does not minimize over `x₀ + K_2(A, r₀)`
(which contains the exact solution with residual `0`). -/
theorem tgcr_km_typo_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A.PosDef ∧ (∀ i < 1, tgcrV A b 0 2 i ≠ 0) ∧
      ‖b - A.toEuclideanLin (tgcrX A b 0 2 1)‖ > 0 ∧
      (∃ x : EuclideanSpace ℝ (Fin 2),
        x - 0 ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b 0) 2 ∧
        ‖b - A.toEuclideanLin x‖ = 0) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hact (x y : ℝ) : A.toEuclideanLin (WithLp.toLp 2 ![x, y]) = WithLp.toLp 2 ![x, 4 * y] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hinner2 (x₁ y₁ x₂ y₂ : ℝ) :
      ⟪(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![x₂, y₂]⟫_ℝ =
        x₁ * x₂ + y₁ * y₂ := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hpos : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _), fun v hv ↦ by
      simp only [A, star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      by_contra hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])⟩
  have hnb : ∀ i < 1, tgcrV A b 0 2 i ≠ 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have hAb : A.toEuclideanLin (A.linearResidual b 0) ≠ 0 := by
      rw [Matrix.linearResidual_zero_right, hact]
      intro h0
      have hc := congrFun (congrArg WithLp.ofLp h0) 0; norm_num at hc
    rw [tgcrV_zero]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hAb)) hAb
  have hr1 : tgcrR A b 0 2 1 = WithLp.toLp 2 ![12 / 17, -3 / 17] := by
    rw [tgcrR_succ, tgcrAlpha_def, tgcrR_zero, tgcrV_zero, Matrix.linearResidual_zero_right,
      inner_inv_norm_smul_smul, hact, hinner2, hinner2]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b] <;> norm_num
  have hr1_pos : ‖b - A.toEuclideanLin (tgcrX A b 0 2 1)‖ > 0 := by
    rw [← Matrix.linearResidual_def, ← tgcrR_eq_linearResidual, hr1]
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hc := congrFun (congrArg WithLp.ofLp h0) 0; norm_num at hc
  refine ⟨hpos, hnb, hr1_pos, (5 / 4 : ℝ) • b - (1 / 4 : ℝ) • A.toEuclideanLin b, ?_, ?_⟩
  · rw [sub_zero, Matrix.linearResidual_zero_right]
    have hb0 : b ∈ Module.End.krylovSubspace A.toEuclideanLin b 2 := by
      simpa using Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin b (by omega : 0 < 2)
    have hb1 : A.toEuclideanLin b ∈ Module.End.krylovSubspace A.toEuclideanLin b 2 := by
      simpa using Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin b (by omega : 1 < 2)
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)
  · have hAx : A.toEuclideanLin ((5 / 4 : ℝ) • b - (1 / 4 : ℝ) • A.toEuclideanLin b) = b := by
      rw [map_sub, map_smul, map_smul, hact, hact]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b] <;> norm_num
    rw [hAx, sub_self, norm_zero]

end TruncatedGCROptimality

/-! ### 4. Symmetric Short-Term Recurrence, SPD Optimality, and Chebyshev Convergence -/

section SymmetricAndPosDef

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_toEuclideanLin_left_of_isSymm {A : Matrix I I ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ I) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (Matrix.isHermitian_iff_isSymm.mpr hA).eq]

private lemma inner_toEuclideanLin_pos_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ I} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv'
  rwa [show ⟪v, A.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) by
    simp [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]]

private lemma tgcr_symm_prebreakdown {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) :
    ∀ t : ℕ, (∀ i < t, tgcrAlpha A b x₀ 1 i ≠ 0) →
      (∀ s ≤ t, tgcrX A b x₀ m s = tgcrX A b x₀ 1 s ∧ tgcrR A b x₀ m s = tgcrR A b x₀ 1 s ∧
        tgcrP A b x₀ m s = tgcrP A b x₀ 1 s ∧ tgcrV A b x₀ m s = tgcrV A b x₀ 1 s) ∧
      (∀ s ≤ t, ∀ i < s, ⟪tgcrR A b x₀ 1 s, tgcrV A b x₀ 1 i⟫_ℝ = 0) ∧
      (∀ i ≤ t, ∀ j ≤ t, i ≠ j → ⟪tgcrV A b x₀ 1 i, tgcrV A b x₀ 1 j⟫_ℝ = 0) ∧
      (∀ s ≤ t, A.toEuclideanLin (tgcrR A b x₀ 1 s) ∈
        Submodule.span ℝ (tgcrV A b x₀ 1 '' Set.Iic s)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        exact ⟨rfl, rfl, by simp [tgcrP_zero], by simp [tgcrV_zero]⟩,
      fun s hs i hi ↦ by omega, fun i hi j hj hij ↦ by omega, fun s hs ↦ ?_⟩
    obtain rfl : s = 0 := by omega
    rw [tgcrR_zero, ← norm_smul_inv_self (A.toEuclideanLin (A.linearResidual b x₀)), ← tgcrV_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩)
  | succ t ih =>
    intro hα
    obtain ⟨hag, hrv, hvv, hAr⟩ := ih (fun i hi ↦ hα i (by omega))
    have hvt_ne : tgcrV A b x₀ 1 t ≠ 0 := fun h0 ↦ hα t (by omega) (by simp [tgcrAlpha_def, h0])
    have hx_eq : tgcrX A b x₀ m (t + 1) = tgcrX A b x₀ 1 (t + 1) := by
      obtain ⟨hx, hr, hp, hv⟩ := hag t le_rfl; simp only [tgcrX_succ, tgcrAlpha_def, hx, hr, hp, hv]
    have hr_eq : tgcrR A b x₀ m (t + 1) = tgcrR A b x₀ 1 (t + 1) := by
      obtain ⟨-, hr, -, hv⟩ := hag t le_rfl; simp only [tgcrR_succ, tgcrAlpha_def, hr, hv]
    have hrv_next : ∀ i < t + 1, ⟪tgcrR A b x₀ 1 (t + 1), tgcrV A b x₀ 1 i⟫_ℝ = 0 := fun i hi ↦ by
      rw [tgcrR_succ, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · rw [tgcrAlpha_def, real_inner_self_eq_norm_sq,
          norm_tgcrV_eq_one_of_ne_zero A b x₀ 1 i hvt_ne, one_pow, mul_one, sub_self]
      · rw [hrv t le_rfl i hlt, hvv t le_rfl i (by omega) (by omega), mul_zero, sub_zero]
    have hrt1_orth_span : ∀ w ∈ Submodule.span ℝ (tgcrV A b x₀ 1 '' Set.Iic t),
        ⟪tgcrR A b x₀ 1 (t + 1), w⟫_ℝ = 0 := fun _ hw ↦
      inner_eq_zero_of_mem_span (by
        rintro _ ⟨i, hi, rfl⟩; rw [Set.mem_Iic] at hi; exact hrv_next i (by omega)) hw
    have hArt1_orth : ∀ i < t,
        ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 i⟫_ℝ = 0 := fun i hi ↦ by
      have hmul : tgcrAlpha A b x₀ 1 i *
          ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 i⟫_ℝ = 0 := by
        rw [← inner_smul_right,
          show tgcrAlpha A b x₀ 1 i • tgcrV A b x₀ 1 i =
            tgcrR A b x₀ 1 i - tgcrR A b x₀ 1 (i + 1) by rw [tgcrR_succ]; abel,
          inner_toEuclideanLin_left_of_isSymm hA, map_sub]
        exact hrt1_orth_span _ (Submodule.sub_mem _
          (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (by omega)))
            (hAr i (by omega)))
          (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (by omega)))
            (hAr (i + 1) (by omega))))
      exact (mul_eq_zero.mp hmul).resolve_left (hα i (by omega))
    have hpre1 : tgcrPreVec A b x₀ 1 t =
        (tgcrR A b x₀ 1 (t + 1) -
          ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 t⟫_ℝ • tgcrP A b x₀ 1 t,
         A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)) -
          ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 t⟫_ℝ • tgcrV A b x₀ 1 t) := by
      rw [tgcrPreVec_eq_mgs_v, show (t + 1) - 1 = t by omega, show (t + 1) - t = 1 by omega]
      simp only [tgcrMGSLoop_succ, tgcrMGSLoop_zero, add_zero]
    have hpre_eq : tgcrPreVec A b x₀ m t = tgcrPreVec A b x₀ 1 t := by
      rw [tgcrPreVec_eq_mgs_v, hr_eq]
      let i₀ := (t + 1) - m; let cnt := (t + 1) - i₀
      have hcongr := tgcrMGSLoop_congr_aux (tgcrP A b x₀ m) (tgcrP A b x₀ 1)
        (tgcrV A b x₀ m) (tgcrV A b x₀ 1) (tgcrV A b x₀ m) (tgcrV A b x₀ 1) i₀ cnt
        (fun i _ hi2 ↦ (hag i (by omega)).2.2.1) (fun i _ hi2 ↦ (hag i (by omega)).2.2.2)
        (fun i _ hi2 ↦ (hag i (by omega)).2.2.2)
        (tgcrR A b x₀ 1 (t + 1), A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)))
      rw [hcongr, tgcrMGSLoop_eq_cgs _ _ i₀ cnt (fun u v _ hu _ hv huv ↦
        hvv u (by omega) v (by omega) huv), hpre1]
      have hsum : ∀ f : ℕ → EuclideanSpace ℝ I,
          ∑ k ∈ Finset.range cnt,
            ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 (i₀ + k)⟫_ℝ • f (i₀ + k) =
          ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 t⟫_ℝ • f t := fun f ↦ by
        rw [Finset.sum_eq_single (cnt - 1)]
        · rw [show i₀ + (cnt - 1) = t by omega]
        · intro k hk hne; rw [Finset.mem_range] at hk
          rw [hArt1_orth (i₀ + k) (by omega), zero_smul]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      rw [hsum (tgcrP A b x₀ 1), hsum (tgcrV A b x₀ 1)]
    have hv_next_orth : ∀ i < t + 1,
        ⟪tgcrV A b x₀ 1 (t + 1), tgcrV A b x₀ 1 i⟫_ℝ = 0 := fun i hi ↦ by
      rw [tgcrV_succ, inner_smul_left, RCLike.conj_to_real, hpre1]; dsimp only
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · rw [real_inner_self_eq_norm_sq, norm_tgcrV_eq_one_of_ne_zero A b x₀ 1 i hvt_ne, one_pow,
          mul_one, sub_self, mul_zero]
      · rw [hArt1_orth i hlt, hvv t le_rfl i (by omega) (by omega), mul_zero, sub_self, mul_zero]
    have hAr_next : A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)) ∈
        Submodule.span ℝ (tgcrV A b x₀ 1 '' Set.Iic (t + 1)) := by
      rw [show A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)) =
          ‖(tgcrPreVec A b x₀ 1 t).2‖ • tgcrV A b x₀ 1 (t + 1) +
          ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (t + 1)), tgcrV A b x₀ 1 t⟫_ℝ • tgcrV A b x₀ 1 t by
        rw [tgcrV_succ, norm_smul_inv_self, hpre1]; dsimp only; abel]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t + 1, Set.mem_Iic.mpr le_rfl, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, Set.mem_Iic.mpr (by omega), rfl⟩))
    refine ⟨fun s hs ↦ ?_, fun s hs i hi ↦ ?_, fun i hi j hj hij ↦ ?_, fun s hs ↦ ?_⟩
    · rcases eq_or_lt_of_le hs with rfl | hlt
      · exact ⟨hx_eq, hr_eq, by rw [tgcrP_succ, tgcrP_succ, hpre_eq],
          by rw [tgcrV_succ, tgcrV_succ, hpre_eq]⟩
      · exact hag s (by omega)
    · rcases eq_or_lt_of_le hs with rfl | hlt
      · exact hrv_next i hi
      · exact hrv s (by omega) i hi
    · rcases eq_or_lt_of_le hi with rfl | _
      · exact hv_next_orth j (by omega)
      · rcases eq_or_lt_of_le hj with rfl | _
        · rw [real_inner_comm]; exact hv_next_orth i (by omega)
        · exact hvv i (by omega) j (by omega) hij
    · rcases eq_or_lt_of_le hs with rfl | hlt
      · exact hAr_next
      · exact hAr s (by omega)

/-- Stagnation law for symmetric `TGCR(m)` (`0 < m`) at the first vanishing step scalar
`tgcrAlpha A b x₀ 1 k₀ = 0`: `⟪r_{k₀}, A r_{k₀}⟫_ℝ = 0`, and for all `j ≥ k₀` both `tgcrX` and
`tgcrR` remain equal to their step-`k₀` values in `TGCR(1)`. -/
theorem tgcr_symm_stagnation_of_tgcrAlpha_eq_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b x₀ : EuclideanSpace ℝ I) {m k₀ : ℕ} (hm : 0 < m)
    (hprev : ∀ i < k₀, tgcrAlpha A b x₀ 1 i ≠ 0) (hzero : tgcrAlpha A b x₀ 1 k₀ = 0) :
    ⟪tgcrR A b x₀ 1 k₀, A.toEuclideanLin (tgcrR A b x₀ 1 k₀)⟫_ℝ = 0 ∧
      ∀ j ≥ k₀, tgcrX A b x₀ m j = tgcrX A b x₀ 1 k₀ ∧ tgcrR A b x₀ m j = tgcrR A b x₀ 1 k₀ ∧
        ∃ c : ℝ, tgcrV A b x₀ m j = c • tgcrV A b x₀ 1 k₀ := by
  obtain ⟨hag, hrv, hvv, hAr⟩ := tgcr_symm_prebreakdown hA b x₀ hm k₀ hprev
  have hrk_orth_span : ∀ w ∈ Submodule.span ℝ (tgcrV A b x₀ 1 '' Set.Iic k₀),
      ⟪tgcrR A b x₀ 1 k₀, w⟫_ℝ = 0 := fun _ hw ↦
    inner_eq_zero_of_mem_span (by
      rintro _ ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hi) with rfl | hlt
      · exact hzero
      · exact hrv k₀ le_rfl i hlt) hw
  have hArk_par : ∃ c : ℝ, A.toEuclideanLin (tgcrR A b x₀ 1 k₀) = c • tgcrV A b x₀ 1 k₀ := by
    cases k₀ with
    | zero =>
      exact ⟨‖A.toEuclideanLin (A.linearResidual b x₀)‖, by
        rw [tgcrV_zero, tgcrR_zero, norm_smul_inv_self]⟩
    | succ s =>
      have hArs_orth : ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (s + 1)), tgcrV A b x₀ 1 s⟫_ℝ = 0 := by
        have hmul : tgcrAlpha A b x₀ 1 s *
            ⟪A.toEuclideanLin (tgcrR A b x₀ 1 (s + 1)), tgcrV A b x₀ 1 s⟫_ℝ = 0 := by
          rw [← inner_smul_right,
            show tgcrAlpha A b x₀ 1 s • tgcrV A b x₀ 1 s =
              tgcrR A b x₀ 1 s - tgcrR A b x₀ 1 (s + 1) by rw [tgcrR_succ]; abel,
            inner_toEuclideanLin_left_of_isSymm hA, map_sub]
          exact hrk_orth_span _ (Submodule.sub_mem _
            (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (by omega)))
              (hAr s (by omega))) (hAr (s + 1) le_rfl))
        exact (mul_eq_zero.mp hmul).resolve_left (hprev s (by omega))
      have hpre1_snd : (tgcrPreVec A b x₀ 1 s).2 = A.toEuclideanLin (tgcrR A b x₀ 1 (s + 1)) := by
        rw [tgcrPreVec_eq_mgs_v, show (s + 1) - 1 = s by omega, show (s + 1) - s = 1 by omega]
        simp only [tgcrMGSLoop_succ, tgcrMGSLoop_zero, add_zero, hArs_orth, zero_smul, sub_zero]
      exact ⟨‖(tgcrPreVec A b x₀ 1 s).2‖, by rw [tgcrV_succ, norm_smul_inv_self, hpre1_snd]⟩
  refine ⟨hrk_orth_span _ (hAr k₀ le_rfl), ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · obtain ⟨hx, hr, -, hv⟩ := hag k₀ le_rfl; exact ⟨hx, hr, 1, by rw [hv, one_smul]⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      obtain ⟨hxs, hrs, cs, hvs⟩ := ih s (by omega) (by omega)
      have hαs : tgcrAlpha A b x₀ m s = 0 := by
        rw [tgcrAlpha_def, hrs, hvs, inner_smul_right, ← tgcrAlpha_def, hzero, mul_zero]
      have hx_succ : tgcrX A b x₀ m (s + 1) = tgcrX A b x₀ 1 k₀ := by
        rw [tgcrX_succ, hαs, zero_smul, add_zero, hxs]
      have hr_succ : tgcrR A b x₀ m (s + 1) = tgcrR A b x₀ 1 k₀ := by
        rw [tgcrR_succ, hαs, zero_smul, sub_zero, hrs]
      have hloop : ∀ c ≤ (s + 1) - ((s + 1) - m),
          ∃ a : ℝ, (tgcrMGSLoop (tgcrP A b x₀ m) (tgcrV A b x₀ m) (tgcrV A b x₀ m)
            ((s + 1) - m) c (tgcrR A b x₀ 1 k₀, A.toEuclideanLin (tgcrR A b x₀ 1 k₀))).2 =
            a • tgcrV A b x₀ 1 k₀ := by
        intro c; induction c with
        | zero => intro _; exact hArk_par
        | succ c ihc =>
          intro hc; obtain ⟨a, ha⟩ := ihc (by omega)
          rw [tgcrMGSLoop_succ]; dsimp only; rw [ha]; set idx := (s + 1) - m + c
          by_cases hidx : idx < k₀
          · rw [(hag idx hidx.le).2.2.2, inner_smul_left, RCLike.conj_to_real,
              hvv k₀ le_rfl idx hidx.le hidx.ne', mul_zero, zero_smul, sub_zero]; exact ⟨a, rfl⟩
          · obtain ⟨-, -, d, hd⟩ := ih idx (by omega) (by omega)
            rw [hd, smul_smul, ← sub_smul]
            exact ⟨a - ⟪a • tgcrV A b x₀ 1 k₀, d • tgcrV A b x₀ 1 k₀⟫_ℝ * d, rfl⟩
      obtain ⟨a, ha⟩ := hloop _ le_rfl
      exact ⟨hx_succ, hr_succ, ‖(tgcrPreVec A b x₀ m s).2‖⁻¹ * a, by
        rw [tgcrV_succ, tgcrPreVec_eq_mgs_v, hr_succ, ha, smul_smul]⟩

/-- Unconditional short-term recurrence equivalence for symmetric matrices: when `A.IsSymm` and
`0 < m`, `TGCR(m)` and `TGCR(1)` produce identical iterates and residuals at every step `k`. -/
theorem tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    tgcrX A b x₀ m k = tgcrX A b x₀ 1 k ∧ tgcrR A b x₀ m k = tgcrR A b x₀ 1 k := by
  by_cases hall : ∀ i < k, tgcrAlpha A b x₀ 1 i ≠ 0
  · obtain ⟨hx, hr, -, -⟩ := (tgcr_symm_prebreakdown hA b x₀ hm k hall).1 k le_rfl; exact ⟨hx, hr⟩
  · push Not at hall; classical
    let k₀ := Nat.find hall
    have hk₀ := Nat.find_spec hall
    have hmin : ∀ i < k₀, tgcrAlpha A b x₀ 1 i ≠ 0 := fun i hi h0 ↦
      Nat.find_min hall hi ⟨lt_trans hi hk₀.1, h0⟩
    have hm_s := (tgcr_symm_stagnation_of_tgcrAlpha_eq_zero hA b x₀ hm hmin hk₀.2).2 k hk₀.1.le
    have h1_s :=
      (tgcr_symm_stagnation_of_tgcrAlpha_eq_zero hA b x₀ zero_lt_one hmin hk₀.2).2 k hk₀.1.le
    exact ⟨hm_s.1.trans h1_s.1.symm, hm_s.2.1.trans h1_s.2.1.symm⟩

/-- Non-breakdown of symmetric `TGCR(m)` (`0 < m`) at step `t` whenever all `TGCR(1)` step scalars
`tgcrAlpha A b x₀ 1 i` for `i ≤ t` are nonzero. -/
theorem tgcrV_ne_zero_of_tgcrAlpha_one_ne_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b x₀ : EuclideanSpace ℝ I) {m t : ℕ} (hm : 0 < m)
    (hα : ∀ i ≤ t, tgcrAlpha A b x₀ 1 i ≠ 0) :
    tgcrV A b x₀ m t ≠ 0 := by
  have hv := ((tgcr_symm_prebreakdown hA b x₀ hm t (fun i hi ↦ hα i hi.le)).1 t le_rfl).2.2.2
  intro h0; exact hα t le_rfl (by simp [tgcrAlpha_def, ← hv, h0])

/-- Positive-definite non-breakdown for `TGCR(m)`: when `A.PosDef`, `0 < m`, and `r_j ≠ 0`, we
have `⟪r_j, A r_j⟫_ℝ > 0`, `v_j ≠ 0`, and `α_j ≠ 0`. -/
theorem tgcrV_ne_zero_and_tgcrAlpha_ne_zero_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) {j : ℕ} (hrj : tgcrR A b x₀ m j ≠ 0) :
    0 < ⟪tgcrR A b x₀ m j, A.toEuclideanLin (tgcrR A b x₀ m j)⟫_ℝ ∧
      tgcrV A b x₀ m j ≠ 0 ∧ tgcrAlpha A b x₀ m j ≠ 0 := by
  have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hpos := inner_toEuclideanLin_pos_of_posDef hA hrj
  have hall : ∀ i ≤ j, tgcrAlpha A b x₀ 1 i ≠ 0 := by
    by_contra hnot; push Not at hnot; classical
    let k₀ := Nat.find hnot
    have hk₀ := Nat.find_spec hnot
    have hmin : ∀ i < k₀, tgcrAlpha A b x₀ 1 i ≠ 0 := fun i hi h0 ↦
      Nat.find_min hnot hi ⟨le_trans hi.le hk₀.1, h0⟩
    obtain ⟨hself0, hstag⟩ := tgcr_symm_stagnation_of_tgcrAlpha_eq_zero hsymm b x₀ hm hmin hk₀.2
    rw [(hstag j hk₀.1).2.1] at hpos; linarith
  obtain ⟨-, hr_eq, -, hv_eq⟩ :=
    (tgcr_symm_prebreakdown hsymm b x₀ hm j (fun i hi ↦ hall i hi.le)).1 j le_rfl
  have hα_ne : tgcrAlpha A b x₀ m j ≠ 0 := by rw [tgcrAlpha_def, hr_eq, hv_eq]; exact hall j le_rfl
  exact ⟨hpos, fun h0 ↦ hα_ne (by simp [tgcrAlpha_def, h0]), hα_ne⟩

/-- Unconditional GMRES equivalence for positive definite `A`: for every `m > 0` and every `k : ℕ`,
`tgcrX A b x₀ m k = A.gmresIterate b x₀ k`. -/
theorem tgcrX_eq_gmresIterate_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    tgcrX A b x₀ m k = A.gmresIterate b x₀ k := by
  have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  let M := max k 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right k 1)
  have hkM : k ≤ M := le_max_left k 1
  rw [(tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm hsymm b x₀ hm k).1.trans
    (tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm hsymm b x₀ hM_pos k).1.symm]
  by_cases hnz : ∀ i < k, tgcrR A b x₀ M i ≠ 0
  · exact tgcrX_eq_gmresIterate_of_le hA.isUnit b x₀ hkM fun i hi ↦
      (tgcrV_ne_zero_and_tgcrAlpha_ne_zero_of_posDef hA b x₀ hM_pos (hnz i hi)).2.1
  · push Not at hnz; classical
    let k₀ := Nat.find hnz
    have hk₀ := Nat.find_spec hnz
    have hk₀_min : ∀ i < k₀, tgcrR A b x₀ M i ≠ 0 := fun i hi h0 ↦
      Nat.find_min hnz hi ⟨lt_trans hi hk₀.1, h0⟩
    have hx_k₀ : tgcrX A b x₀ M k₀ = A.gmresIterate b x₀ k₀ :=
      tgcrX_eq_gmresIterate_of_le hA.isUnit b x₀ (le_trans hk₀.1.le hkM) fun i hi ↦
        (tgcrV_ne_zero_and_tgcrAlpha_ne_zero_of_posDef hA b x₀ hM_pos (hk₀_min i hi)).2.1
    have hα_prev : ∀ i < k₀, tgcrAlpha A b x₀ 1 i ≠ 0 := fun i hi ↦
      (tgcrV_ne_zero_and_tgcrAlpha_ne_zero_of_posDef hA b x₀ zero_lt_one (by
        rw [← (tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm hsymm b x₀ hM_pos i).2]
        exact hk₀_min i hi)).2.2
    have hα_k₀ : tgcrAlpha A b x₀ 1 k₀ = 0 := by
      have hr1 : tgcrR A b x₀ 1 k₀ = 0 := by
        rw [← (tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm hsymm b x₀ hM_pos k₀).2]
        exact hk₀.2
      simp [tgcrAlpha_def, hr1]
    have hx_stag : tgcrX A b x₀ M k = tgcrX A b x₀ M k₀ :=
      ((tgcr_symm_stagnation_of_tgcrAlpha_eq_zero hsymm b x₀ hM_pos hα_prev hα_k₀).2 k
        hk₀.1.le).1.trans
      ((tgcr_symm_stagnation_of_tgcrAlpha_eq_zero hsymm b x₀ hM_pos hα_prev hα_k₀).2 k₀
        le_rfl).1.symm
    have hres_k₀ : b - A.toEuclideanLin (tgcrX A b x₀ M k₀) = 0 := by
      rw [← Matrix.linearResidual_def, ← tgcrR_eq_linearResidual, hk₀.2]
    have hgmres_le := (Matrix.isLeast_norm_sub_gmresIterate hA.isUnit b x₀ k).2
      ⟨tgcrX A b x₀ M k₀, by
        rw [hx_k₀]; exact Module.End.krylovSubspace_mono _ _ hk₀.1.le
          (Matrix.gmresIterate_sub_mem_krylovSubspace hA.isUnit b x₀ k₀), rfl⟩
    rw [hres_k₀, norm_zero] at hgmres_le
    have hAx_eq : A.toEuclideanLin (tgcrX A b x₀ M k₀) =
        A.toEuclideanLin (A.gmresIterate b x₀ k) :=
      (sub_eq_zero.mp hres_k₀).symm.trans
        (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hgmres_le (norm_nonneg _))))
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    have hfinal : tgcrX A b x₀ M k₀ = A.gmresIterate b x₀ k := by
      apply WithLp.ofLp_injective 2
      have hmul : ∀ u : EuclideanSpace ℝ I,
          (A⁻¹.toEuclideanLin (A.toEuclideanLin u)).ofLp = u.ofLp := fun u ↦ by
        change A⁻¹ *ᵥ (A *ᵥ u.ofLp) = u.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      simpa only [hmul] using congrArg (fun v ↦ (A⁻¹.toEuclideanLin v).ofLp) hAx_eq
    exact hx_stag.trans hfinal

end SymmetricAndPosDef

end Papers.arxiv_2210_12573
