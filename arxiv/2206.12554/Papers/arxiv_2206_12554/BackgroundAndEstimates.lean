module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12554.SpectralModel

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Background Kaczmarz Convergence Theorems and QuantileRK Analysis

Background convergence guarantees and sharpness counterexamples for randomized, averaged block,
noisy, and quantile-filtered Kaczmarz methods under standard Lean axioms (`arXiv:2206.12554`).

## Main declarations

* **Consistent and block Kaczmarz**: `Papers.«arxiv-2206.12554».strohmer_vershynin_rk_convergence`,
  `Papers.«arxiv-2206.12554».necoara_averaged_rbk_convergence`,
  `Papers.«arxiv-2206.12554».necoara_averaged_rbk_uniformRowFinset_convergence`,
  `Papers.«arxiv-2206.12554».not_necoara_averaged_rbk_unrestrained_dist`.
* **Noisy Kaczmarz**: `Papers.«arxiv-2206.12554».needell_noisy_rk_l2_convergence`,
  `Papers.«arxiv-2206.12554».needell_noisy_rk_convergence`,
  `Papers.«arxiv-2206.12554».not_needell_noisy_rk_col_dim_horizon`.
* **Steinerberger QuantileRK**: `Papers.«arxiv-2206.12554».steinerbergerRate_pos_iff`,
  `Papers.«arxiv-2206.12554».expected_sq_error_quantileRKStepOfBlockPMF_le`,
  `Papers.«arxiv-2206.12554».expected_sq_error_quantileRKBlockIterPMF_le`,
  `Papers.«arxiv-2206.12554».expected_sq_error_quantileRKRejectIterPMF_le`,
  `Papers.«arxiv-2206.12554».steinerberger_quantileRK_block_general_convergence`,
  `Papers.«arxiv-2206.12554».steinerberger_quantileRK_block_convergence`,
  `Papers.«arxiv-2206.12554».steinerberger_quantileRK_reject_convergence`,
  `Papers.«arxiv-2206.12554».not_steinerberger_without_unit_rows`,
  `Papers.«arxiv-2206.12554».not_steinerberger_noninteger_qm`,
  `Papers.«arxiv-2206.12554».steinerberger_quantileRK_corrupted_witness`.

## Source correspondence

Corresponds to `arxiv_new.tex` (`arXiv:2206.12554`):
* `\label{thm:rkconv}` (Theorem 1.2): `strohmer_vershynin_rk_convergence`.
* `\label{thm:avebrkconv}` (Theorem 1.3): `necoara_averaged_rbk_convergence`,
  `necoara_averaged_rbk_uniformRowFinset_convergence`,
  `not_necoara_averaged_rbk_unrestrained_dist`.
* Section 1.2.3 (Needell 2010 noisy RK): `needell_noisy_rk_l2_convergence`,
  `needell_noisy_rk_convergence`, `not_needell_noisy_rk_col_dim_horizon`.
* `\label{thm:steiner}` (Theorem 1.7): `steinerbergerRate_pos_iff`,
  `expected_sq_error_quantileRKStepOfBlockPMF_le`,
  `steinerberger_quantileRK_block_general_convergence`,
  `steinerberger_quantileRK_block_convergence`, `steinerberger_quantileRK_reject_convergence`,
  `not_steinerberger_without_unit_rows`, `not_steinerberger_noninteger_qm`.

## Formalization notes

1. Prior to `\label{thm:avebrkconv}` (`arxiv_new.tex:432`), the prose states that Theorem 1.3 holds
   without restraint on `\mathcal{D}` beyond fixed block size; uniform row-inclusion marginals
   `\mathbb{P}(i \in \tau) = |\tau| / m` are required
   (`not_necoara_averaged_rbk_unrestrained_dist`).
2. The noisy RK theorem (`arxiv_new.tex:450`) prints `(n / \sigma_{\min}^2) \|r\|_\infty^2` with
   column dimension `n` instead of row count `m` (`not_needell_noisy_rk_col_dim_horizon`).
3. `\label{thm:steiner}` (`arxiv_new.tex:492–505`) omits unit row norms
   (`not_steinerberger_without_unit_rows`) and prints `(1 - c_{A, \beta, q})^k`, which requires
   scaling by `q m / \lceil q m \rceil` on accepted blocks when `q m` is non-integer or by `q`
   under rejection sampling (`not_steinerberger_noninteger_qm`).
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator ProbabilityTheory

/-! ### Private Helpers -/

private lemma eq_inner_rowLp_of_toEuclideanLin_eq {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n}
    (hcons : A.toEuclideanLin x_star = WithLp.toLp 2 b) (i : m) :
    b i = ⟪A.rowLp i, x_star⟫_ℝ := by
  have hi : (A.toEuclideanLin x_star) i = (WithLp.toLp 2 b) i := congr_arg (fun y ↦ y i) hcons
  rw [A.toEuclideanLin_apply_eq_inner_rowLp] at hi; exact hi.symm

private lemma minSingularValue_sq_and_opNorm_sq_of_norm_sq_eq {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) {c : ℝ}
    (h : ∀ v : EuclideanSpace ℝ n, ‖A.toEuclideanLin v‖ ^ 2 = c * ‖v‖ ^ 2) :
    A.minSingularValue ^ 2 = c ∧ ‖A‖ ^ 2 = c := by
  let T := A.toEuclideanLin
  let idx_min : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨Fintype.card n - 1, by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
  let idx_max : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩
  refine ⟨?_, ?_⟩
  · rw [Matrix.minSingularValue_def, ← T.norm_apply_rightSingularBasis idx_min, h,
      T.rightSingularBasis.norm_eq_one idx_min, one_pow, mul_one]
  · rw [Matrix.l2_opNorm_eq_singularValues_zero, ← T.norm_apply_rightSingularBasis idx_max, h,
      T.rightSingularBasis.norm_eq_one idx_max, one_pow, mul_one]

private lemma nonneg_of_step_sq_error_le {m n : Type*} [Nonempty m] [Fintype n]
    {A : Matrix m n ℝ} (hunit : A.HasUnitNormRows)
    {K : EuclideanSpace ℝ n → PMF (EuclideanSpace ℝ n)} {x_star : EuclideanSpace ℝ n} {ρ : ℝ}
    (hone : ∀ x, ∫ y, ‖y - x_star‖ ^ 2 ∂(K x).toMeasure ≤ ρ * ‖x - x_star‖ ^ 2) : 0 ≤ ρ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hn : Nonempty n := by
    by_contra hne; have : IsEmpty n := not_nonempty_iff.mp hne
    exact hunit.rowLp_ne_zero i₀ (Subsingleton.elim _ _)
  obtain ⟨j₀⟩ := hn
  have h1 := (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (hone (x_star + EuclideanSpace.single j₀ (1 : ℝ)))
  rw [add_sub_cancel_left, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := n)).1 j₀,
    one_pow, mul_one] at h1
  exact h1

private def balancedTwoColMatrix (r : ℕ) : Matrix (Fin (2 * r)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val < r then (if j.val = 0 then 1 else 0) else (if j.val = 1 then 1 else 0)

private lemma balancedTwoColMatrix_spectral (r : ℕ) :
    (balancedTwoColMatrix r).HasUnitNormRows ∧
      (balancedTwoColMatrix r).minSingularValue ^ 2 = r ∧
      ‖balancedTwoColMatrix r‖ ^ 2 = r ∧
      ∀ (k : ℕ) (δ : ℝ), δ ≤ 1 → (k : ℝ) ≤ δ * (2 * (r : ℝ)) →
        ((k - r : ℕ) : ℝ) ≤ restrictedMinSingularValueSq (balancedTwoColMatrix r) δ := by
  let A := balancedTwoColMatrix r
  have hunit : A.HasUnitNormRows := by
    rw [Matrix.hasUnitNormRows_iff]; intro i
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Matrix.norm_rowLp_sq, Fin.sum_univ_two]
    by_cases hi : i.val < r <;> simp [A, balancedTwoColMatrix, hi]
  have hsub (τ : Finset (Fin (2 * r))) (v : EuclideanSpace ℝ (Fin 2)) :
      ‖(A.finsetRowSubmatrix τ).toEuclideanLin v‖ ^ 2 =
        ((τ.filter fun i ↦ i.val < r).card : ℝ) * (v 0) ^ 2 +
          ((τ.filter fun i ↦ ¬ i.val < r).card : ℝ) * (v 1) ^ 2 := by
    rw [A.norm_finsetRowSubmatrix_toEuclideanLin_sq, ← τ.sum_filter_add_sum_filter_not (·.val < r)]
    have hrow (i : Fin (2 * r)) :
        ⟪A.rowLp i, v⟫_ℝ ^ 2 = if i.val < r then (v 0) ^ 2 else (v 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      by_cases hi : i.val < r <;> simp [A, balancedTwoColMatrix, hi]
    simp_rw [hrow]
    have h1 : ∑ i ∈ τ.filter (·.val < r), (if i.val < r then (v 0) ^ 2 else (v 1) ^ 2) =
        ((τ.filter (·.val < r)).card : ℝ) * (v 0) ^ 2 :=
      (Finset.sum_congr rfl (g := fun _ ↦ (v 0) ^ 2) fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]).trans (by simp)
    have h2 : ∑ i ∈ τ.filter (¬ ·.val < r), (if i.val < r then (v 0) ^ 2 else (v 1) ^ 2) =
        ((τ.filter (¬ ·.val < r)).card : ℝ) * (v 1) ^ 2 :=
      (Finset.sum_congr rfl (g := fun _ ↦ (v 1) ^ 2) fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]).trans (by simp)
    rw [h1, h2]
  have hL : ((Finset.univ : Finset (Fin (2 * r))).filter (·.val < r)).card = r := by
    simpa using Finset.card_bij (s := (Finset.univ : Finset (Fin (2 * r))).filter (·.val < r))
      (t := (Finset.univ : Finset (Fin r))) (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  have hR : ((Finset.univ : Finset (Fin (2 * r))).filter (¬ ·.val < r)).card = r := by
    have htot := (Finset.univ : Finset (Fin (2 * r))).card_filter_add_card_filter_not (·.val < r)
    rw [hL, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hspec := minSingularValue_sq_and_opNorm_sq_of_norm_sq_eq A (c := r) fun v ↦ by
    have hu : ‖A.toEuclideanLin v‖ ^ 2 =
        ‖(A.finsetRowSubmatrix Finset.univ).toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, A.norm_finsetRowSubmatrix_toEuclideanLin_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [A.toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs]
    rw [hu, hsub Finset.univ v, hL, hR, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
  refine ⟨hunit, hspec.1, hspec.2, fun k δ hδ1 hkδ ↦ ?_⟩
  rw [le_restrictedMinSingularValueSq_iff A hδ1]; intro τ hτ
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hτ
  have hk_τ : k ≤ τ.card := by exact_mod_cast (hkδ.trans hτ)
  have hle_L : (τ.filter (·.val < r)).card ≤ r :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ τ))).trans_eq hL
  have hle_R : (τ.filter (¬ ·.val < r)).card ≤ r :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ τ))).trans_eq hR
  have hsum_τ := τ.card_filter_add_card_filter_not (·.val < r)
  have hlo_L : ((k - r : ℕ) : ℝ) ≤ (τ.filter (·.val < r)).card := by exact_mod_cast (by omega)
  have hlo_R : ((k - r : ℕ) : ℝ) ≤ (τ.filter (¬ ·.val < r)).card := by exact_mod_cast (by omega)
  let T := (A.finsetRowSubmatrix τ).toEuclideanLin
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨1, by rw [finrank_euclideanSpace]; decide⟩
  let u := T.rightSingularBasis idx
  have hu_sum : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have hu1 : ‖u‖ ^ 2 = 1 := by rw [T.rightSingularBasis.norm_eq_one idx, one_pow]
    rw [← hu1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [Matrix.minSingularValue_def, Fintype.card_fin, ← T.norm_apply_rightSingularBasis idx,
    hsub τ u]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-! ### 1. Strohmer–Vershynin Randomized Kaczmarz Convergence (Theorem 1.2) -/

/-- **Strohmer–Vershynin randomized Kaczmarz convergence** (`\label{thm:rkconv}`, Theorem 1.2):
for `A ≠ 0` and consistent `A.toEuclideanLin x_star = b`, randomized Kaczmarz iterates contract in
expectation at rate `1 - σ_min(A)^2 / ‖A‖_F^2`. -/
theorem strohmer_vershynin_rk_convergence {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hcons : A.toEuclideanLin x_star = WithLp.toLp 2 b) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF b hA x₀ k).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  exact A.expected_sq_error_kaczmarzIterPMF_le hA (eq_inner_rowLp_of_toEuclideanLin_eq hcons) x₀ k

/-! ### 2. Necoara Randomized Averaged Block Kaczmarz (Theorem 1.3 & Erratum 1) -/

/-- **Necoara randomized averaged block Kaczmarz convergence** (`\label{thm:avebrkconv}`,
Theorem 1.3): under unit-norm rows, fixed block size `s ≥ 1`, uniform row-inclusion marginals
`s / |m|`, consistent `A x_star = b`, and step size `α = s / σ_{D, max}^2`, the expected squared
error contracts at rate `1 - s * σ_min(A)^2 / (|m| * σ_{D, max}^2)`. -/
theorem necoara_averaged_rbk_convergence {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n}
    {D : PMF (Finset m)} {s : ℕ} {α : ℝ} (hunit : A.HasUnitNormRows) (hs_pos : 1 ≤ s)
    (hcard : ∀ τ ∈ D.support, τ.card = s)
    (hmarg : ∀ i : m, D.toMeasure.real {τ | i ∈ τ} = (s : ℝ) / Fintype.card m)
    (hcons : A.toEuclideanLin x_star = WithLp.toLp 2 b)
    (hα : α = (s : ℝ) / A.blockSketchMaxSingularValueSq D) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b α D x₀ k).toMeasure ≤
      (1 - (s : ℝ) * A.minSingularValue ^ 2 /
        ((Fintype.card m : ℝ) * A.blockSketchMaxSingularValueSq D)) ^ k *
          ‖x₀ - x_star‖ ^ 2 := by
  exact A.expected_sq_error_averagedBlockKaczmarzIterPMF_le hunit hs_pos hcard hmarg
    (eq_inner_rowLp_of_toEuclideanLin_eq hcons) hα x₀ k

/-- **Uniform `s`-block Necoara convergence**: specialization of `necoara_averaged_rbk_convergence`
to `Matrix.uniformRowFinsetPMF m s hs_le` (`1 ≤ s ≤ m`), discharging the marginal condition. -/
theorem necoara_averaged_rbk_uniformRowFinset_convergence {m s : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix (Fin m) n ℝ} {b : Fin m → ℝ} {x_star : EuclideanSpace ℝ n}
    {α : ℝ} (hunit : A.HasUnitNormRows) (hs_pos : 1 ≤ s) (hs_le : s ≤ m)
    (hcons : A.toEuclideanLin x_star = WithLp.toLp 2 b)
    (hα : α = (s : ℝ) / A.blockSketchMaxSingularValueSq (Matrix.uniformRowFinsetPMF m s hs_le))
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b α
        (Matrix.uniformRowFinsetPMF m s hs_le) x₀ k).toMeasure ≤
      (1 - (s : ℝ) * A.minSingularValue ^ 2 /
        ((m : ℝ) * A.blockSketchMaxSingularValueSq (Matrix.uniformRowFinsetPMF m s hs_le))) ^ k *
          ‖x₀ - x_star‖ ^ 2 := by
  exact A.expected_sq_error_averagedBlockKaczmarz_uniformRowFinsetPMF_le hunit hs_pos hs_le
    (eq_inner_rowLp_of_toEuclideanLin_eq hcons) hα x₀ k

/-- **Counterexample to unrestrained block sampling in Theorem 1.3** (Erratum 1, refuting
`arxiv_new.tex:432`): on `Fin 2 × Fin 2` there exist a full-rank unit-row matrix `A`, consistent
`A x_star = b`, and a `1`-block distribution `D` failing Theorem 1.3 at `k = 1` without uniform
row-inclusion marginals. -/
theorem not_necoara_averaged_rbk_unrestrained_dist :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (x_star x₀ : EuclideanSpace ℝ (Fin 2)) (D : PMF (Finset (Fin 2))),
      A.HasUnitNormRows ∧ 0 < A.minSingularValue ∧
        A.toEuclideanLin x_star = WithLp.toLp 2 b ∧
        (∀ τ ∈ D.support, τ.card = 1) ∧
        ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(A.averagedBlockKaczmarzIterPMF b
              (1 / A.blockSketchMaxSingularValueSq D) D x₀ 1).toMeasure ≤
            (1 - 1 * A.minSingularValue ^ 2 /
              (2 * A.blockSketchMaxSingularValueSq D)) ^ 1 * ‖x₀ - x_star‖ ^ 2) := by
  have hσ_sq : (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue ^ 2 = 1 :=
    (minSingularValue_sq_and_opNorm_sq_of_norm_sq_eq (1 : Matrix (Fin 2) (Fin 2) ℝ) (c := 1)
      fun v ↦ by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp).1
  obtain ⟨hunit, hcard, _, _, hnot⟩ :=
    Matrix.not_expected_sq_error_averagedBlockKaczmarz_nonuniform_fin_two
  refine ⟨1, 0, 0, WithLp.toLp 2 ![0, 1], PMF.pure {0}, hunit,
    by nlinarith [Matrix.minSingularValue_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ)],
    by simp, hcard, ?_⟩
  simpa [Fintype.card_fin] using hnot

/-! ### 3. Needell Noisy Randomized Kaczmarz (Theorem 1.4 & Erratum 2) -/

/-- **Needell noisy randomized Kaczmarz `ℓ²` convergence horizon**: for `A ≠ 0` with
`0 < A.minSingularValue`, consistent `A x_star = b`, and noise `r : m → ℝ`, randomized Kaczmarz on
`b + r` converges up to `(∑ i, (r i)^2) / σ_min(A)^2`. -/
theorem needell_noisy_rk_l2_convergence {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hσ : 0 < A.minSingularValue) (hcons : A.toEuclideanLin x_star = WithLp.toLp 2 b) (r : m → ℝ)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF (b + r) hA x₀ k).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2 +
        (∑ i : m, (r i) ^ 2) / A.minSingularValue ^ 2 := by
  have hbr : ∀ i : m, (b + r) i = ⟪A.rowLp i, x_star⟫_ℝ + r i := fun i ↦ by
    rw [Pi.add_apply, eq_inner_rowLp_of_toEuclideanLin_eq hcons i]
  exact A.expected_sq_error_noisy_kaczmarzIterPMF_le hA hσ hbr x₀ k

/-- **Needell noisy randomized Kaczmarz `ℓ^∞` convergence horizon** (repaired Theorem 1.4,
`arxiv_new.tex:447–452`): randomized Kaczmarz on `A x = b + r` converges up to the row-dimension
error horizon `(|m| / σ_min(A)^2) * ‖r‖^2`. -/
theorem needell_noisy_rk_convergence {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n} (hA : A ≠ 0)
    (hσ : 0 < A.minSingularValue) (hcons : A.toEuclideanLin x_star = WithLp.toLp 2 b) (r : m → ℝ)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF (b + r) hA x₀ k).toMeasure ≤
      (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ k * ‖x₀ - x_star‖ ^ 2 +
        (Fintype.card m : ℝ) / A.minSingularValue ^ 2 * ‖r‖ ^ 2 := by
  have hbr : ∀ i : m, (b + r) i = ⟪A.rowLp i, x_star⟫_ℝ + r i := fun i ↦ by
    rw [Pi.add_apply, eq_inner_rowLp_of_toEuclideanLin_eq hcons i]
  exact A.expected_sq_error_noisy_kaczmarzIterPMF_linfty_le hA hσ hbr x₀ k

/-- **Counterexample to the column-dimension factor `n / σ_min^2` in Theorem 1.4** (Erratum 2,
refuting `arxiv_new.tex:450`): on `Fin 6 × Fin 2` there exist a full-rank unit-row matrix `A`,
consistent `A x_star = b`, and noise `r` where one noisy RK step has expected squared error `1`
exceeding `(1 - σ_min^2 / ‖A‖_F^2) * ‖x₀ - x_star‖^2 + (2 / σ_min^2) * ‖r‖^2 = 2 / 3`. -/
theorem not_needell_noisy_rk_col_dim_horizon :
    ∃ (A : Matrix (Fin 6) (Fin 2) ℝ) (hA : A ≠ 0) (b r : Fin 6 → ℝ)
      (x_star x₀ : EuclideanSpace ℝ (Fin 2)),
      A.HasUnitNormRows ∧ 0 < A.minSingularValue ∧
        A.toEuclideanLin x_star = WithLp.toLp 2 b ∧
        ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(A.kaczmarzIterPMF (b + r) hA x₀ 1).toMeasure ≤
            (1 - A.minSingularValue ^ 2 / A.frobLp ^ 2) ^ 1 * ‖x₀ - x_star‖ ^ 2 +
              (Fintype.card (Fin 2) : ℝ) / A.minSingularValue ^ 2 * ‖r‖ ^ 2) := by
  obtain ⟨hunit, hσ_sq, -, -⟩ := balancedTwoColMatrix_spectral 3
  let A : Matrix (Fin 6) (Fin 2) ℝ := balancedTwoColMatrix 3
  have hA : A ≠ 0 := hunit.ne_zero
  have hσ_pos : 0 < A.minSingularValue := by
    have hpos : (0 : ℝ) < A.minSingularValue ^ 2 := by rw [hσ_sq]; norm_num
    exact lt_of_le_of_ne A.minSingularValue_nonneg (fun h0 ↦ by simp [← h0] at hpos)
  let b : Fin 6 → ℝ := 0
  let r : Fin 6 → ℝ := fun _ ↦ 1
  have hr_norm : ‖r‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [r])
    (le_trans (by simp [r]) (norm_le_pi_norm r 0))
  have hstep_sq (i : Fin 6) : ‖A.kaczmarzRowStep (b + r) i 0 - 0‖ ^ 2 = 1 := by
    rw [A.norm_kaczmarzRowStep_sub_sq_of_add (hunit.rowLp_ne_zero i) (r_i := 1) (by simp [b, r]) 0,
      Matrix.hasUnitNormRows_iff.mp hunit i]
    simp
  have hint : ∫ x, ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ∂
      (A.kaczmarzIterPMF (b + r) hA 0 1).toMeasure = 1 := by
    rw [Matrix.kaczmarzIterPMF_succ, Matrix.kaczmarzIterPMF_zero, PMF.pure_bind,
      Matrix.kaczmarzStepPMF_def,
      PMF.integral_map_of_support_finite (A.support_finite_rowNormIndexPMF hA)]
    simp_rw [hstep_sq]; simp
  refine ⟨A, hA, b, r, 0, 0, hunit, hσ_pos, by simp [b], ?_⟩
  rw [hint, hσ_sq, hr_norm, Fintype.card_fin]; norm_num

/-! ### 4. Steinerberger QuantileRK Convergence (Theorem 1.7, Errata & Corrupted Witness) -/

/-- Equivalence between `0 < steinerbergerRate A β q` and the spectral-corruption threshold of
Theorem 1.7 (`\label{thm:steiner}`, `arxiv_new.tex:495`, `503`) whenever `A ≠ 0` and `0 < q`,
`β < q`. -/
theorem steinerbergerRate_pos_iff {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : A ≠ 0) {β q : ℝ} (hq0 : 0 < q) (hβq : β < q) :
    0 < steinerbergerRate A β q ↔
      (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
        restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hqb_pos : 0 < q - β := sub_pos.mpr hβq
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
  set s := restrictedMinSingularValueSq A (q - β)
  set M := ‖A‖ ^ 2
  set mr := (Fintype.card m : ℝ)
  set E := 2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)
  have hfac_pos : 0 < (q - β) * M / (q ^ 2 * mr) := by positivity
  have hident :
      steinerbergerRate A β q = ((q - β) * M / (q ^ 2 * mr)) * (s / M - (q / (q - β)) * E) := by
    rw [steinerbergerRate_def]; dsimp only [s, M, mr, E]
    field_simp [hq0.ne', hm_pos.ne', hqb_pos.ne', hA_sq_pos.ne']
  rw [hident, mul_pos_iff_of_pos_left hfac_pos, sub_pos]

private lemma sum_norm_kaczmarzRowStep_sub_sq_le {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n}
    {β q : ℝ} (hunit : A.HasUnitNormRows) (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q)
    (hqβ : q < 1 - β) (x : EuclideanSpace ℝ n) {B : Finset m}
    (hB_card : q * (Fintype.card m : ℝ) ≤ (B.card : ℝ))
    (hB_res : ∀ i ∈ B, absResidual A b x i ≤ residualQuantile A b q x) :
    ∑ i ∈ B, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2) ≤
      -(q * (Fintype.card m : ℝ) * steinerbergerRate A β q) * ‖x - x_star‖ ^ 2 := by
  classical
  have hβ_nn : 0 ≤ β := (corruptionRate_nonneg A b x_star).trans hβ
  have hq_pos : 0 < q := hβ_nn.trans_lt hq0
  have h1qβ_pos : 0 < 1 - q - β := by linarith
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  set e := x - x_star
  set Q := residualQuantile A b q x
  have hQ_nn : 0 ≤ Q := residualQuantile_nonneg A b q x
  let B₁ : Finset m := B.filter (· ∈ uncorruptedRows A b x_star)
  let B₂ : Finset m := B.filter (· ∉ uncorruptedRows A b x_star)
  have hpart_sum : ∑ i ∈ B, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2) =
      (∑ i ∈ B₁, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2)) +
        ∑ i ∈ B₂, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2) :=
    (B.sum_filter_add_sum_filter_not (· ∈ uncorruptedRows A b x_star) _).symm
  have hpart_card : (B.card : ℝ) = (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast (B.card_filter_add_card_filter_not (· ∈ uncorruptedRows A b x_star)).symm
  have hB₂_card : (B₂.card : ℝ) ≤ β * (Fintype.card m : ℝ) := by
    have hsub : B₂ ⊆ corruptedRows A b x_star := fun i hi ↦
      mem_corruptedRows_iff.mpr fun heq ↦
        (Finset.mem_filter.mp hi).2 (mem_uncorruptedRows_iff.mpr heq)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((card_corruptedRows_eq_mul A b x_star).trans_le (mul_le_mul_of_nonneg_right hβ hm_pos.le))
  have hB₁_card : (q - β) * (Fintype.card m : ℝ) ≤ (B₁.card : ℝ) := by linarith
  have hsum_B₁ : ∑ i ∈ B₁, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2) ≤
      -(((q - β) / q) * restrictedMinSingularValueSq A (q - β) * ‖e‖ ^ 2) := by
    have hterm₁ (i : m) (hi : i ∈ B₁) :
        ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2 = -⟪A.rowLp i, e⟫_ℝ ^ 2 := by
      have hbi : b i = ⟪A.rowLp i, x_star⟫_ℝ :=
        mem_uncorruptedRows_iff.mp (Finset.mem_filter.mp hi).2
      rw [A.norm_kaczmarzRowStep_sub_sq_of_eq (hunit.rowLp_ne_zero i) hbi x,
        Matrix.hasUnitNormRows_iff.mp hunit i]
      ring
    have hsub_lb : restrictedMinSingularValueSq A (q - β) * ‖e‖ ^ 2 ≤
        ∑ i ∈ B₁, ⟪A.rowLp i, e⟫_ℝ ^ 2 :=
      (mul_le_mul_of_nonneg_right (restrictedMinSingularValueSq_le_of_card_ge A hB₁_card)
        (sq_nonneg _)).trans
        (((A.finsetRowSubmatrix B₁).sq_minSingularValue_mul_norm_sq_le e).trans_eq
          (A.norm_finsetRowSubmatrix_toEuclideanLin_sq B₁ e))
    have hscaled : ((q - β) / q) * restrictedMinSingularValueSq A (q - β) * ‖e‖ ^ 2 ≤
        restrictedMinSingularValueSq A (q - β) * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (restrictedMinSingularValueSq_nonneg A _)
          ((div_le_one hq_pos).mpr (by linarith))) (sq_nonneg _)
    rw [Finset.sum_congr rfl hterm₁, Finset.sum_neg_distrib]; linarith
  have hsum_B₂ : ∑ i ∈ B₂, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2) ≤
      ‖A‖ ^ 2 * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) * ‖e‖ ^ 2 := by
    have hterm₂ (i : m) (hi : i ∈ B₂) :
        ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2 ≤ 2 * Q * |⟪e, A.rowLp i⟫_ℝ| + Q ^ 2 := by
      have hres : |b i - ⟪A.rowLp i, x⟫_ℝ| ≤ Q :=
        (absResidual_symm A b x i).trans_le (hB_res i (Finset.mem_filter.mp hi).1)
      have hnorm1 : ‖A.rowLp i‖ = 1 := Matrix.hasUnitNormRows_iff.mp hunit i
      have hstep : A.kaczmarzRowStep b i x - x_star =
          e + (b i - ⟪A.rowLp i, x⟫_ℝ) • A.rowLp i := by
        rw [Matrix.kaczmarzRowStep_def, hnorm1, one_pow, div_one]; dsimp only [e]; abel
      rw [hstep, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnorm1, mul_one,
        real_inner_smul_right]
      have hmid : (b i - ⟪A.rowLp i, x⟫_ℝ) * ⟪e, A.rowLp i⟫_ℝ ≤ Q * |⟪e, A.rowLp i⟫_ℝ| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right hres (abs_nonneg _)))
      linarith [pow_le_pow_left₀ (abs_nonneg _) hres 2]
    have hQ_bound : Q ≤ ‖A‖ / (Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (1 - q - β)) * ‖e‖ :=
      residualQuantile_le A b x_star x hβ hq_pos hqβ
    have hcoh : ∑ i ∈ B₂, |⟪e, A.rowLp i⟫_ℝ| ≤
        ‖A‖ * (Real.sqrt β * Real.sqrt (Fintype.card m : ℝ)) * ‖e‖ := by
      have hsqrt_B₂ : Real.sqrt (B₂.card : ℝ) ≤ Real.sqrt β * Real.sqrt (Fintype.card m : ℝ) :=
        (Real.sqrt_le_sqrt hB₂_card).trans_eq (Real.sqrt_mul hβ_nn _)
      exact (sum_abs_inner_rowLp_le_sigma_max A B₂ e).trans <| by gcongr
    have hsqrt_m_pos : 0 < Real.sqrt (Fintype.card m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsqrt_1qβ_pos : 0 < Real.sqrt (1 - q - β) := Real.sqrt_pos.mpr h1qβ_pos
    have hfirst : 2 * Q * (∑ i ∈ B₂, |⟪e, A.rowLp i⟫_ℝ|) ≤
        ‖A‖ ^ 2 * (2 * Real.sqrt β / Real.sqrt (1 - q - β)) * ‖e‖ ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hQ_bound zero_le_two) hcoh
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hsqrt_m_pos.ne', hsqrt_1qβ_pos.ne'])
    have hsecond : (B₂.card : ℝ) * Q ^ 2 ≤ ‖A‖ ^ 2 * (β / (1 - q - β)) * ‖e‖ ^ 2 :=
      (mul_le_mul hB₂_card (pow_le_pow_left₀ hQ_nn hQ_bound 2) (sq_nonneg _)
        (by positivity)).trans_eq (by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt h1qβ_pos.le]
          field_simp [hm_pos.ne', h1qβ_pos.ne'])
    calc ∑ i ∈ B₂, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖e‖ ^ 2)
        ≤ ∑ i ∈ B₂, (2 * Q * |⟪e, A.rowLp i⟫_ℝ| + Q ^ 2) := Finset.sum_le_sum hterm₂
      _ = 2 * Q * (∑ i ∈ B₂, |⟪e, A.rowLp i⟫_ℝ|) + (B₂.card : ℝ) * Q ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ‖A‖ ^ 2 * (2 * Real.sqrt β / Real.sqrt (1 - q - β)) * ‖e‖ ^ 2 +
            ‖A‖ ^ 2 * (β / (1 - q - β)) * ‖e‖ ^ 2 := add_le_add hfirst hsecond
      _ = ‖A‖ ^ 2 * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) * ‖e‖ ^ 2 := by
            ring
  have hrate_eq : -(q * (Fintype.card m : ℝ) * steinerbergerRate A β q) =
      -((q - β) / q) * restrictedMinSingularValueSq A (q - β) +
        ‖A‖ ^ 2 * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) := by
    rw [steinerbergerRate_def]; field_simp [hq_pos.ne', hm_pos.ne']; ring
  rw [hpart_sum, hrate_eq]; linarith

/-- **One-step expectation bound for accepted-block QuantileRK** over any `τ : Finset m` satisfying
`IsQuantileBlock A b q x τ`. -/
theorem expected_sq_error_quantileRKStepOfBlockPMF_le {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n}
    {β q : ℝ} (hunit : A.HasUnitNormRows) (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q)
    (hqβ : q < 1 - β) (x : EuclideanSpace ℝ n) {τ : Finset m} (hτ : IsQuantileBlock A b q x τ) :
    ∫ y, ‖y - x_star‖ ^ 2 ∂(quantileRKStepOfBlockPMF A b τ x).toMeasure ≤
      (1 - (q * (Fintype.card m : ℝ) / (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ)) *
        steinerbergerRate A β q) * ‖x - x_star‖ ^ 2 := by
  have hq_pos : 0 < q := ((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0
  have hτ_ne : τ.Nonempty := hτ.nonempty hq_pos
  have hτ_pos : (0 : ℝ) < τ.card := Nat.cast_pos.mpr hτ_ne.card_pos
  obtain ⟨hcard_eq, hres_le, -⟩ := isQuantileBlock_iff.mp hτ
  have hsum := sum_norm_kaczmarzRowStep_sub_sq_le hunit hβ hq0 hqβ x hτ.card_ge hres_le
  rw [integral_quantileRKStepOfBlockPMF A b hτ_ne x]
  have hsplit : ∑ i ∈ τ, ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 =
      (τ.card : ℝ) * ‖x - x_star‖ ^ 2 +
        ∑ i ∈ τ, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsplit, mul_add, inv_mul_cancel_left₀ hτ_pos.ne']
  have hdiv : (τ.card : ℝ)⁻¹ *
      ∑ i ∈ τ, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2) ≤
      -(q * (Fintype.card m : ℝ) / (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ)) *
        steinerbergerRate A β q * ‖x - x_star‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hτ_pos.le)).trans_eq (by rw [hcard_eq]; ring)
  linarith

/-- **Multi-step expectation bound for accepted-block QuantileRK** on `[LinearOrder m]` for all
real `q ∈ (β, 1 - β)`. -/
theorem expected_sq_error_quantileRKBlockIterPMF_le {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x_star : EuclideanSpace ℝ n} {β q : ℝ} (hunit : A.HasUnitNormRows)
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ k).toMeasure ≤
      (1 - (q * (Fintype.card m : ℝ) / (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ)) *
        steinerbergerRate A β q) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  have hq_mem : q ∈ Set.Ioc 0 1 :=
    ⟨((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0,
      by linarith [corruptionRate_nonneg A b x_star]⟩
  have hone (x : EuclideanSpace ℝ n) :
      ∫ y, ‖y - x_star‖ ^ 2 ∂(quantileRKBlockStepPMF A b q x).toMeasure ≤
        (1 - (q * (Fintype.card m : ℝ) / (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ)) *
          steinerbergerRate A β q) * ‖x - x_star‖ ^ 2 := by
    rw [quantileRKBlockStepPMF_def]
    exact expected_sq_error_quantileRKStepOfBlockPMF_le hunit hβ hq0 hqβ x
      (isQuantileBlock_quantileBlock A b hq_mem x)
  rw [quantileRKBlockIterPMF_def]
  exact PMF.integral_iterBind_le_pow (support_finite_quantileRKBlockStepPMF A b q)
    (nonneg_of_step_sq_error_le hunit hone) hone x₀ k

/-- **Multi-step expectation bound for rejection-sampling QuantileRK** (`quantileRKRejectIterPMF`)
for all real `q ∈ (β, 1 - β)`. -/
theorem expected_sq_error_quantileRKRejectIterPMF_le {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n}
    {β q : ℝ} (hunit : A.HasUnitNormRows) (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q)
    (hqβ : q < 1 - β) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ k).toMeasure ≤
      (1 - q * steinerbergerRate A β q) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  classical
  have hq_pos : 0 < q := ((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0
  have hq_le1 : q ≤ 1 := by linarith [corruptionRate_nonneg A b x_star]
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hone (x : EuclideanSpace ℝ n) :
      ∫ y, ‖y - x_star‖ ^ 2 ∂(quantileRKRejectStepPMF A b q x).toMeasure ≤
        (1 - q * steinerbergerRate A β q) * ‖x - x_star‖ ^ 2 := by
    let B : Finset m := Finset.univ.filter fun i ↦ absResidual A b x i ≤ residualQuantile A b q x
    have hsum := sum_norm_kaczmarzRowStep_sub_sq_le hunit hβ hq0 hqβ x
      (le_card_le_residualQuantile A b hq_pos hq_le1 x) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    rw [integral_quantileRKRejectStepPMF A b q x]
    have hpoint (i : m) :
        ‖(if absResidual A b x i ≤ residualQuantile A b q x then A.kaczmarzRowStep b i x
          else x) - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2 =
        if i ∈ B then ‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2 else 0 := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> ring
    have hsplit : (∑ i : m,
        ‖(if absResidual A b x i ≤ residualQuantile A b q x then A.kaczmarzRowStep b i x
          else x) - x_star‖ ^ 2) =
        (Fintype.card m : ℝ) * ‖x - x_star‖ ^ 2 +
          ∑ i ∈ B, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2) := by
      have hsub := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hpoint i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_filter] at hsub
      have hB_eq : Finset.univ.filter (· ∈ B) = B := by ext i; simp
      rw [hB_eq] at hsub; linarith
    rw [hsplit, mul_add, inv_mul_cancel_left₀ hm_pos.ne']
    have hdiv : (Fintype.card m : ℝ)⁻¹ *
        ∑ i ∈ B, (‖A.kaczmarzRowStep b i x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2) ≤
        -(q * steinerbergerRate A β q) * ‖x - x_star‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
        (by field_simp [hm_pos.ne'])
    linarith
  rw [quantileRKRejectIterPMF_def]
  exact PMF.integral_iterBind_le_pow (support_finite_quantileRKRejectStepPMF A b q)
    (nonneg_of_step_sq_error_le hunit hone) hone x₀ k

/-- **Steinerberger QuantileRK convergence for general real `q ∈ (β, 1 - β)`** (repaired
Theorem 1.7 on `quantileRKBlockIterPMF`): under unit-norm rows and the spectral-corruption
threshold, `0 < steinerbergerRate A β q` and accepted-block QuantileRK contracts at rate
`1 - (q * |m| / ⌈q * |m|⌉₊) * steinerbergerRate A β q`. -/
theorem steinerberger_quantileRK_block_general_convergence {m n : Type*} [Fintype m]
    [LinearOrder m] [Nonempty m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x_star : EuclideanSpace ℝ n} {β q : ℝ} (hunit : A.HasUnitNormRows)
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    0 < steinerbergerRate A β q ∧
      ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ k).toMeasure ≤
        (1 - (q * (Fintype.card m : ℝ) / (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ)) *
          steinerbergerRate A β q) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  have hq_pos : 0 < q := ((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0
  exact ⟨(steinerbergerRate_pos_iff hunit.ne_zero hq_pos hq0).mpr hcond,
    expected_sq_error_quantileRKBlockIterPMF_le hunit hβ hq0 hqβ x₀ k⟩

/-- **Steinerberger QuantileRK convergence for integer `q * |m|`** (`\label{thm:steiner}`,
Theorem 1.7 on `quantileRKBlockIterPMF`): when `(⌈q * |m|⌉₊ : ℝ) = q * |m|`, accepted-block
QuantileRK contracts at the exact printed rate `1 - steinerbergerRate A β q` with
`0 < steinerbergerRate A β q`. -/
theorem steinerberger_quantileRK_block_convergence {m n : Type*} [Fintype m] [LinearOrder m]
    [Nonempty m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x_star : EuclideanSpace ℝ n} {β q : ℝ} (hunit : A.HasUnitNormRows)
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    0 < steinerbergerRate A β q ∧
      ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ k).toMeasure ≤
        (1 - steinerbergerRate A β q) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  obtain ⟨hpos, hiter⟩ :=
    steinerberger_quantileRK_block_general_convergence hunit hβ hq0 hqβ hcond x₀ k
  have hqm_pos : 0 < q * (Fintype.card m : ℝ) :=
    mul_pos (((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0)
      (Nat.cast_pos.mpr Fintype.card_pos)
  rw [hqm, div_self hqm_pos.ne', one_mul] at hiter
  exact ⟨hpos, hiter⟩

/-- **Steinerberger QuantileRK convergence under rejection sampling** (repaired Theorem 1.7 on
`quantileRKRejectIterPMF` without `[LinearOrder m]` or integrality of `q * |m|`): for all real
`q ∈ (β, 1 - β)`, `0 < steinerbergerRate A β q` and rejection-sampling QuantileRK contracts at
rate `1 - q * steinerbergerRate A β q`. -/
theorem steinerberger_quantileRK_reject_convergence {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {x_star : EuclideanSpace ℝ n}
    {β q : ℝ} (hunit : A.HasUnitNormRows) (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q)
    (hqβ : q < 1 - β)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    0 < steinerbergerRate A β q ∧
      ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ k).toMeasure ≤
        (1 - q * steinerbergerRate A β q) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  have hq_pos : 0 < q := ((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0
  exact ⟨(steinerbergerRate_pos_iff hunit.ne_zero hq_pos hq0).mpr hcond,
    expected_sq_error_quantileRKRejectIterPMF_le hunit hβ hq0 hqβ x₀ k⟩

private def constTwoOneMatrix (c : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c

private lemma constTwoOneMatrix_counterexample (c q : ℝ) (hc : 0 < c) (hq0 : 0 < q)
    (hq_half : q ≤ 1 / 2) (hrate : 1 < c ^ 2 / (2 * q)) :
    let A := constTwoOneMatrix c
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    0 < A.minSingularValue ∧ corruptionRate A 0 0 ≤ 0 ∧
      ((q / (q - 0)) * (2 * Real.sqrt 0 / Real.sqrt (1 - q - 0) + 0 / (1 - q - 0)) <
        restrictedMinSingularValueSq A (q - 0) / ‖A‖ ^ 2) ∧
      ¬ (∫ x, ‖x - 0‖ ^ 2 ∂(quantileRKBlockIterPMF A 0 q x₀ 1).toMeasure ≤
          (1 - steinerbergerRate A 0 q) ^ 1 * ‖x₀ - 0‖ ^ 2) ∧
      ¬ (∫ x, ‖x - 0‖ ^ 2 ∂(quantileRKRejectIterPMF A 0 q x₀ 1).toMeasure ≤
          (1 - steinerbergerRate A 0 q) ^ 1 * ‖x₀ - 0‖ ^ 2) := by
  let A := constTwoOneMatrix c
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hfull := minSingularValue_sq_and_opNorm_sq_of_norm_sq_eq A (c := 2 * c ^ 2) fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Matrix.toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs]
    simp [A, constTwoOneMatrix, PiLp.inner_apply]; ring
  have hτ_eq (τ : Finset (Fin 2)) :
      (A.finsetRowSubmatrix τ).minSingularValue ^ 2 = (τ.card : ℝ) * c ^ 2 :=
    (minSingularValue_sq_and_opNorm_sq_of_norm_sq_eq (A.finsetRowSubmatrix τ) fun v ↦ by
      rw [A.norm_finsetRowSubmatrix_toEuclideanLin_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [A, constTwoOneMatrix, PiLp.inner_apply, Real.norm_eq_abs, sq_abs]
      ring).1
  have hs_eq : restrictedMinSingularValueSq A (q - 0) = c ^ 2 := by
    refine le_antisymm ?_ ?_
    · have h0 : (q - 0) * (Fintype.card (Fin 2) : ℝ) ≤ (({0} : Finset (Fin 2)).card : ℝ) := by
        simp; linarith
      simpa [hτ_eq {0}] using restrictedMinSingularValueSq_le_of_card_ge A h0
    · rw [le_restrictedMinSingularValueSq_iff A (by linarith)]; intro τ hτ
      have hpos : 1 ≤ τ.card := by
        by_contra! hlt; have h0 : τ.card = 0 := by omega
        simp [h0] at hτ; linarith
      have h1 : (1 : ℝ) ≤ τ.card := by exact_mod_cast hpos
      rw [hτ_eq τ]; nlinarith [sq_pos_of_pos hc]
  have hσ_pos : 0 < A.minSingularValue := by nlinarith [A.minSingularValue_nonneg, hfull.1]
  have hcorr : corruptionRate A 0 0 ≤ 0 := by
    have hempty : corruptedRows A 0 0 = ∅ := by ext i; simp
    simp [corruptionRate_def, hempty]
  have hcond : (q / (q - 0)) * (2 * Real.sqrt 0 / Real.sqrt (1 - q - 0) + 0 / (1 - q - 0)) <
      restrictedMinSingularValueSq A (q - 0) / ‖A‖ ^ 2 := by
    rw [hs_eq, hfull.2]; simp [div_pos (sq_pos_of_pos hc) (by positivity : (0 : ℝ) < 2 * c ^ 2)]
  have hc_gt : 1 < steinerbergerRate A 0 q := by
    have heq : steinerbergerRate A 0 q = c ^ 2 / (2 * q) := by
      rw [steinerbergerRate_def, hs_eq, hfull.2, Fintype.card_fin]; simp
      field_simp [hq0.ne']
    linarith
  have hx₀_sq : ‖x₀ - 0‖ ^ 2 = 1 := by simp [x₀]
  refine ⟨hσ_pos, hcorr, hcond, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hnn := integral_nonneg (μ := (quantileRKBlockIterPMF A 0 q x₀ 1).toMeasure) fun y ↦
      sq_nonneg ‖y - (0 : EuclideanSpace ℝ (Fin 1))‖
    rw [pow_one, hx₀_sq, mul_one] at hle; linarith
  · have hnn := integral_nonneg (μ := (quantileRKRejectIterPMF A 0 q x₀ 1).toMeasure) fun y ↦
      sq_nonneg ‖y - (0 : EuclideanSpace ℝ (Fin 1))‖
    rw [pow_one, hx₀_sq, mul_one] at hle; linarith

/-- **Counterexample to Theorem 1.7 without unit-norm rows** (Erratum 3a, refuting
`arxiv_new.tex:492–505` when `HasUnitNormRows` is omitted): on `Fin 2 × Fin 1`, `A = 10` satisfies
all printed hypotheses of Theorem 1.7 with `β = 0`, `q = 1 / 2`, and integer `q m = 1`, yet fails
`(1 - steinerbergerRate A β q)^1 * ‖x₀ - x*‖^2` for both QuantileRK formulations. -/
theorem not_steinerberger_without_unit_rows :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (x_star x₀ : EuclideanSpace ℝ (Fin 1)) (β q : ℝ),
      0 < A.minSingularValue ∧
        corruptionRate A b x_star ≤ β ∧ β < q ∧ q < 1 - β ∧
        (Nat.ceil (q * (Fintype.card (Fin 2) : ℝ)) : ℝ) = q * (Fintype.card (Fin 2) : ℝ) ∧
        (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
          restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 ∧
        ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ 1).toMeasure ≤
            (1 - steinerbergerRate A β q) ^ 1 * ‖x₀ - x_star‖ ^ 2) ∧
        ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ 1).toMeasure ≤
            (1 - steinerbergerRate A β q) ^ 1 * ‖x₀ - x_star‖ ^ 2) := by
  obtain ⟨hσ, hcorr, hcond, hblk, hrej⟩ :=
    constTwoOneMatrix_counterexample 10 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨constTwoOneMatrix 10, 0, 0, EuclideanSpace.single 0 1, 0, 1 / 2, hσ, hcorr, by norm_num,
    by norm_num, by simp [Fintype.card_fin], hcond, hblk, hrej⟩

/-- **Counterexample to unscaled `(1 - steinerbergerRate A β q)^k` for non-integer `q m`**
(Erratum 3b, refuting `arxiv_new.tex:499` without `q m / ⌈q m⌉` or `q` scaling): on `Fin 2 × Fin 1`,
the unit-row full-rank matrix `A = 1` with `β = 0` and `q = 1 / 10` satisfies all hypotheses of
Theorem 1.7 including `HasUnitNormRows`, yet fails `(1 - steinerbergerRate A β q)^1 * ‖x₀ - x*‖^2`
for both QuantileRK formulations. -/
theorem not_steinerberger_noninteger_qm :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ)
      (x_star x₀ : EuclideanSpace ℝ (Fin 1)) (β q : ℝ),
      A.HasUnitNormRows ∧ 0 < A.minSingularValue ∧
        corruptionRate A b x_star ≤ β ∧ β < q ∧ q < 1 - β ∧
        (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
          restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 ∧
        ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ 1).toMeasure ≤
            (1 - steinerbergerRate A β q) ^ 1 * ‖x₀ - x_star‖ ^ 2) ∧
        ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ 1).toMeasure ≤
            (1 - steinerbergerRate A β q) ^ 1 * ‖x₀ - x_star‖ ^ 2) := by
  have hunit : (constTwoOneMatrix 1).HasUnitNormRows := by
    rw [Matrix.hasUnitNormRows_iff]; intro i
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Matrix.norm_rowLp_sq, Fin.sum_univ_one]
    simp [constTwoOneMatrix]
  obtain ⟨hσ, hcorr, hcond, hblk, hrej⟩ :=
    constTwoOneMatrix_counterexample 1 (1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨constTwoOneMatrix 1, 0, 0, EuclideanSpace.single 0 1, 0, 1 / 10, hunit, hσ, hcorr,
    by norm_num, by norm_num, hcond, hblk, hrej⟩

/-- **Overdetermined corrupted-system convergence witness for Theorem 1.7**: on `Fin 200 × Fin 2`
with non-scalar target `x_star = ![1, 2]`, nonzero corruption rate `β = 1 / 200`, and `q = 3 / 4`
(`q m = 150`), all hypotheses of `steinerberger_quantileRK_block_convergence` and
`steinerberger_quantileRK_reject_convergence` hold jointly with `0 < steinerbergerRate A β q`. -/
theorem steinerberger_quantileRK_corrupted_witness :
    ∃ (A : Matrix (Fin 200) (Fin 2) ℝ) (b : Fin 200 → ℝ) (x_star : EuclideanSpace ℝ (Fin 2))
      (β q : ℝ),
      A.HasUnitNormRows ∧ 0 < A.minSingularValue ∧ x_star ≠ 0 ∧
        0 < β ∧ corruptionRate A b x_star = β ∧ β < q ∧ q < 1 - β ∧
        (Nat.ceil (q * (Fintype.card (Fin 200) : ℝ)) : ℝ) = q * (Fintype.card (Fin 200) : ℝ) ∧
        (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
          restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 ∧
        0 < steinerbergerRate A β q := by
  obtain ⟨hunit, hσ_sq, hop_sq, hs_lb_gen⟩ := balancedTwoColMatrix_spectral 100
  let A : Matrix (Fin 200) (Fin 2) ℝ := balancedTwoColMatrix 100
  have hσ_pos : 0 < A.minSingularValue := by
    have hpos : (0 : ℝ) < A.minSingularValue ^ 2 := by rw [hσ_sq]; norm_num
    exact lt_of_le_of_ne A.minSingularValue_nonneg (fun h0 ↦ by simp [← h0] at hpos)
  have hs_lb : (49 : ℝ) ≤ restrictedMinSingularValueSq A (3 / 4 - 1 / 200) := by
    have h := hs_lb_gen 149 (3 / 4 - 1 / 200) (by norm_num) (by norm_num)
    exact_mod_cast h
  let x_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hx_ne : x_star ≠ 0 := fun h0 ↦ by
    have h1 : x_star 0 = 0 := congr_arg (fun y ↦ y 0) h0; simp [x_star] at h1
  let b : Fin 200 → ℝ := fun i ↦ if i = 0 then 100 else ⟪A.rowLp i, x_star⟫_ℝ
  have hcorr_set : corruptedRows A b x_star = {0} := by
    ext i; rw [mem_corruptedRows_iff, Finset.mem_singleton]
    rcases eq_or_ne i 0 with rfl | hne
    · simp only [b, ↓reduceIte]; rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [A, balancedTwoColMatrix, x_star]
    · simp [b, hne]
  have hcorr_rate : corruptionRate A b x_star = 1 / 200 := by
    rw [corruptionRate_def, hcorr_set, Finset.card_singleton, Fintype.card_fin]; norm_num
  have hcond :
      ((3 / 4 : ℝ) / (3 / 4 - 1 / 200)) *
        (2 * Real.sqrt (1 / 200) / Real.sqrt (1 - 3 / 4 - 1 / 200) +
          (1 / 200) / (1 - 3 / 4 - 1 / 200)) <
        restrictedMinSingularValueSq A (3 / 4 - 1 / 200) / ‖A‖ ^ 2 := by
    have hsqrt_ratio : Real.sqrt (1 / 200 : ℝ) / Real.sqrt (1 - 3 / 4 - 1 / 200) = 1 / 7 := by
      have hsub : (1 : ℝ) - 3 / 4 - 1 / 200 = 49 * (1 / 200) := by norm_num
      have h49 : Real.sqrt (49 : ℝ) = 7 := by
        rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsub, Real.sqrt_mul (by norm_num), h49]
      have hpos : 0 < Real.sqrt (1 / 200 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos.ne']
    have hlhs : ((3 / 4 : ℝ) / (3 / 4 - 1 / 200)) *
        (2 * Real.sqrt (1 / 200) / Real.sqrt (1 - 3 / 4 - 1 / 200) +
          (1 / 200) / (1 - 3 / 4 - 1 / 200)) = 2250 / 7301 := by
      rw [mul_div_assoc (2 : ℝ), hsqrt_ratio]; norm_num
    have hop100 : ‖A‖ ^ 2 = 100 := by
      change ‖balancedTwoColMatrix 100‖ ^ 2 = 100; rw [hop_sq]; norm_num
    have hrhs : (49 / 100 : ℝ) ≤ restrictedMinSingularValueSq A (3 / 4 - 1 / 200) / ‖A‖ ^ 2 := by
      rw [hop100]; exact div_le_div_of_nonneg_right hs_lb (by norm_num)
    linarith
  refine ⟨A, b, x_star, 1 / 200, 3 / 4, hunit, hσ_pos, hx_ne, by norm_num, hcorr_rate,
    by norm_num, by norm_num, ?_, hcond,
    (steinerbergerRate_pos_iff hunit.ne_zero (by norm_num) (by norm_num)).mpr hcond⟩
  rw [Fintype.card_fin]; norm_num

end Papers.arxiv_2206_12554
