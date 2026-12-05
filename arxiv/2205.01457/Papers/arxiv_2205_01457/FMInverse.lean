module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v1),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01457.FMModel

import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Kronecker–Sherman–Morrison Inverse, Sparse Oracle, and FM CTR Proximal Recovery

Formalization of the Kronecker product algebraic and invertibility identities, the linear-time
Kronecker–Sherman–Morrison inverse-times-vector formula for factorization machine latent blocks,
sparse-support (`a_i = 0`) invariance of the dual evaluation and primal recovery oracles, and
end-to-end equivalence and global minimizer recovery for the FM CTR proximal subproblem, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2205_01457.kronecker_add_right`,
  `Papers.arxiv_2205_01457.add_kronecker_left`: Kronecker distributivity over addition.
* `Papers.arxiv_2205_01457.kronecker_inv`,
  `Papers.arxiv_2205_01457.isUnit_kronecker_iff_and_inv`: Kronecker product invertibility and
  inverse identity `(P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹`.
* `Papers.arxiv_2205_01457.vec_mul_mul_transpose_eq_kronecker_mulVec`,
  `Papers.arxiv_2205_01457.kronecker_one_mulVec_vec`: column-vectorization identities for
  Kronecker products.
* `Papers.arxiv_2205_01457.exists_fm_lemma12_singularity_counterexample`:
  `3 × 3` counterexample exhibiting singularity of `s • fmTildeMat a y + η⁻¹ • 1` under the
  literal step-size bound.
* `Papers.arxiv_2205_01457.smul_fmTildeMat_add_inv_one_inv`,
  `Papers.arxiv_2205_01457.fm_kronecker_inv_mulVec_vec`: repaired Sherman–Morrison and
  Kronecker inverse-vector identities (`fm_kronecker_inv_mulVec_vec_of_fmSpectralBound`,
  `fm_kronecker_inv_mulVec_vec_of_zero_or_one`).
* `Papers.arxiv_2205_01457.fm_phi_decomposed_sparse`: sparse-support decomposition of
  `⟪z, (s • fmQuadMat a y k + η⁻¹ • 1)⁻¹ z⟫` (`fmDualEval`, `fmDualConst`).
* `Papers.arxiv_2205_01457.fmCTR_sparse_dual_and_unique_primal_minimizer`,
  `Papers.arxiv_2205_01457.fmCTR_recovery_of_fmSpectralBound`,
  `Papers.arxiv_2205_01457.fmCTR_recovery_of_zero_or_one`:
  end-to-end sparse dual equivalence and unique global primal minimizer recovery for FM CTR.

## Source correspondence

* Section 5.5.2 (`lem:kron_props`, `proxpt.tex:1544-1552`):
  `kronecker_add_right`, `add_kronecker_left`, `kronecker_inv`, `isUnit_kronecker_iff_and_inv`,
  `vec_mul_mul_transpose_eq_kronecker_mulVec`, `kronecker_one_mulVec_vec`.
* Section 5.5.2 (`lem:fm_efficient_inv`, `proxpt.tex:1554-1578`):
  `exists_fm_lemma12_singularity_counterexample`, `smul_fmTildeMat_add_inv_one_inv`,
  `fm_kronecker_inv_mulVec_vec`.
* Sparse oracle and `FMCTR` (`eq:fm_phi_decomposed_sparse`, `proxpt.tex:1657-1760`):
  `fm_phi_decomposed_sparse`, `fmCTR_sparse_dual_and_unique_primal_minimizer`,
  `fmCTR_recovery_of_fmSpectralBound`, `fmCTR_recovery_of_zero_or_one`.

## Source erratum

In `arXiv:2205.01457v1` Section 5.5.2 (Lemma 12 / `lem:fm_efficient_inv`), the literal step-size
condition `η < 1 / max(‖a‖_∞^2, ‖a‖_2^2 - ‖a‖_∞^2)` permits `a = (28, 17, 17)`, `y = 1`, `s = 1`,
`η = 1 / 833 < 1 / 784`, where the Sherman–Morrison denominator
`1 - ∑_i η y s a_i^2 / (1 + η y s a_i^2)` vanishes and `s Ã + η⁻¹ I` is singular
(`exists_fm_lemma12_singularity_counterexample`). Under positive definiteness of `s Ã + η⁻¹ I` and
positive diagonal denominators (ensured by both the repaired general bound
`η * fmSpectralBound a < 1` and the `{0, 1}` feature-indicator bound
`η * max 1 (EuclideanSpace.l0Norm a - 1) < 1`), the denominator is strictly positive and the
identity holds.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Kronecker Matrix NNReal RealInnerProductSpace

/-! ### Kronecker product distributivity, invertibility, and vectorization -/

section KroneckerProperties

/-- Left distributivity of the Kronecker product over matrix addition:
`P ⊗ₖ (Q + R) = P ⊗ₖ Q + P ⊗ₖ R`. -/
theorem kronecker_add_right {l m n p α : Type*} [Mul α] [Add α] [LeftDistribClass α]
    (P : Matrix l m α) (Q R : Matrix n p α) :
    P ⊗ₖ (Q + R) = P ⊗ₖ Q + P ⊗ₖ R :=
  Matrix.kroneckerMap_add_right _ mul_add P Q R

/-- Right distributivity of the Kronecker product over matrix addition:
`(P + Q) ⊗ₖ R = P ⊗ₖ R + Q ⊗ₖ R`. -/
theorem add_kronecker_left {l m n p α : Type*} [Mul α] [Add α] [RightDistribClass α]
    (P Q : Matrix l m α) (R : Matrix n p α) :
    (P + Q) ⊗ₖ R = P ⊗ₖ R + Q ⊗ₖ R :=
  Matrix.kroneckerMap_add_left _ add_mul P Q R

/-- Inverse of a Kronecker product of invertible square matrices: `(P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹`. -/
theorem kronecker_inv {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {P : Matrix m m R} {Q : Matrix n n R}
    (hP : IsUnit P) (hQ : IsUnit Q) :
    IsUnit (P ⊗ₖ Q) ∧ (P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹ := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hR : (P ⊗ₖ Q) * (P⁻¹ ⊗ₖ Q⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv P hP_det,
      Matrix.mul_nonsing_inv Q hQ_det, Matrix.one_kronecker_one]
  have hL : (P⁻¹ ⊗ₖ Q⁻¹) * (P ⊗ₖ Q) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul P hP_det,
      Matrix.nonsing_inv_mul Q hQ_det, Matrix.one_kronecker_one]
  have hu : IsUnit (P ⊗ₖ Q) := ⟨⟨P ⊗ₖ Q, P⁻¹ ⊗ₖ Q⁻¹, hR, hL⟩, rfl⟩
  have hPQ_det : IsUnit (P ⊗ₖ Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hu, ?_⟩
  calc (P ⊗ₖ Q)⁻¹
      = (P ⊗ₖ Q)⁻¹ * ((P ⊗ₖ Q) * (P⁻¹ ⊗ₖ Q⁻¹)) := by rw [hR, mul_one]
    _ = ((P ⊗ₖ Q)⁻¹ * (P ⊗ₖ Q)) * (P⁻¹ ⊗ₖ Q⁻¹) := by rw [Matrix.mul_assoc]
    _ = P⁻¹ ⊗ₖ Q⁻¹ := by rw [Matrix.nonsing_inv_mul _ hPQ_det, one_mul]

/-- Invertibility characterization and inverse formula for Kronecker products over a field on
nonempty index types: `(IsUnit P ∧ IsUnit Q) ↔ IsUnit (P ⊗ₖ Q)` and `(P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹`. -/
theorem isUnit_kronecker_iff_and_inv {m n K : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    (P : Matrix m m K) (Q : Matrix n n K) :
    ((IsUnit P ∧ IsUnit Q) ↔ IsUnit (P ⊗ₖ Q)) ∧
      (IsUnit P → IsUnit Q → (P ⊗ₖ Q)⁻¹ = P⁻¹ ⊗ₖ Q⁻¹) := by
  refine ⟨⟨fun ⟨hP, hQ⟩ ↦ (kronecker_inv hP hQ).1, fun hPQ ↦ ?_⟩,
    fun hP hQ ↦ (kronecker_inv hP hQ).2⟩
  have hPQ_det : IsUnit (P ⊗ₖ Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hPQ
  have hinj : ∀ w : m × n → K, (P ⊗ₖ Q) *ᵥ w = 0 → w = 0 := fun w hw ↦ by
    calc w = (1 : Matrix (m × n) (m × n) K) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = ((P ⊗ₖ Q)⁻¹ * (P ⊗ₖ Q)) *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hPQ_det]
      _ = (P ⊗ₖ Q)⁻¹ *ᵥ ((P ⊗ₖ Q) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  refine ⟨?_, ?_⟩
  · by_contra hP
    have hdet0 : P.det = 0 := by
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hP
    obtain ⟨u, hu_ne, hPu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    let j₀ : n := Classical.arbitrary n
    let v : n → K := Pi.single j₀ 1
    let w : m × n → K := fun ij ↦ u ij.1 * v ij.2
    have hw0 : (P ⊗ₖ Q) *ᵥ w = 0 := by
      rw [Matrix.kronecker_mulVec_mul P Q u v, hPu]
      ext ij; simp
    have hw_eq := hinj w hw0
    have h1 := congrFun hw_eq (i₀, j₀)
    exact hi₀ (by simpa [w, v] using h1)
  · by_contra hQ
    have hdet0 : Q.det = 0 := by
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hQ
    obtain ⟨v, hv_ne, hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    let i₀ : m := Classical.arbitrary m
    let u : m → K := Pi.single i₀ 1
    let w : m × n → K := fun ij ↦ u ij.1 * v ij.2
    have hw0 : (P ⊗ₖ Q) *ᵥ w = 0 := by
      rw [Matrix.kronecker_mulVec_mul P Q u v, hQv]
      ext ij; simp
    have hw_eq := hinj w hw0
    have h1 := congrFun hw_eq (i₀, j₀)
    exact hj₀ (by simpa [w, u] using h1)

/-- Column-vectorization identity `(R ⊗ₖ P) *ᵥ Q.vec = (P * Q * Rᵀ).vec`. -/
theorem vec_mul_mul_transpose_eq_kronecker_mulVec {l m n p R_ring : Type*} [CommSemiring R_ring]
    [Fintype m] [Fintype n] (P : Matrix l m R_ring) (Q : Matrix m n R_ring)
    (R : Matrix p n R_ring) :
    (R ⊗ₖ P) *ᵥ Q.vec = (P * Q * Rᵀ).vec :=
  Matrix.kronecker_mulVec_vec P Q R

/-- Right-multiplication vectorization specialization
`(R ⊗ₖ 1) *ᵥ Q.vec = (Q * Rᵀ).vec`. -/
theorem kronecker_one_mulVec_vec {k m p R_ring : Type*} [CommSemiring R_ring]
    [Fintype k] [DecidableEq k] [Fintype m] (Q : Matrix k m R_ring) (R : Matrix p m R_ring) :
    (R ⊗ₖ (1 : Matrix k k R_ring)) *ᵥ Q.vec = (Q * Rᵀ).vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul]

end KroneckerProperties

/-! ### Kronecker–Sherman–Morrison inverse and Lemma 12 singularity erratum -/

section FMEfficientInverse

/-- Diagonal vector `i ↦ η / (1 + η * y * s * a_i^2)` in the Sherman–Morrison decomposition of
`(s • fmTildeMat a y + η⁻¹ • 1)⁻¹`. -/
def fmDiagVec {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) (i : Fin d) : ℝ :=
  η / (1 + η * y * s * a i ^ 2)

/-- Unapplied defining formula for `fmDiagVec`. -/
theorem fmDiagVec_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmDiagVec a y η s = fun i ↦ η / (1 + η * y * s * a i ^ 2) := (rfl)

/-- Coordinate evaluation formula for `fmDiagVec`. -/
@[simp] theorem fmDiagVec_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) (i : Fin d) :
    fmDiagVec a y η s i = η / (1 + η * y * s * a i ^ 2) := (rfl)

/-- Diagonal matrix `D = diag(fmDiagVec a y η s)` in the Sherman–Morrison decomposition. -/
def fmDiagMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fmDiagVec a y η s)

/-- Unapplied defining formula for `fmDiagMat`. -/
theorem fmDiagMat_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmDiagMat a y η s = Matrix.diagonal (fmDiagVec a y η s) := (rfl)

/-- Entrywise evaluation formula for `fmDiagMat`. -/
@[simp] theorem fmDiagMat_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ)
    (i j : Fin d) :
    fmDiagMat a y η s i j = if i = j then fmDiagVec a y η s i else 0 := by
  simp [fmDiagMat, Matrix.diagonal_apply]

/-- Rank-one interaction vector `r_i = (η * a_i) / (1 + η * y * s * a_i^2)`. -/
def fmRVec {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) (i : Fin d) : ℝ :=
  (η * a i) / (1 + η * y * s * a i ^ 2)

/-- Unapplied defining formula for `fmRVec`. -/
theorem fmRVec_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmRVec a y η s = fun i ↦ (η * a i) / (1 + η * y * s * a i ^ 2) := (rfl)

/-- Coordinate evaluation formula for `fmRVec`. -/
@[simp] theorem fmRVec_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) (i : Fin d) :
    fmRVec a y η s i = (η * a i) / (1 + η * y * s * a i ^ 2) := (rfl)

/-- Identity `D *ᵥ a = r` relating `fmDiagMat` and `fmRVec`. -/
theorem fmDiagMat_mulVec_eq_fmRVec {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmDiagMat a y η s *ᵥ a.ofLp = fmRVec a y η s := by
  ext i
  rw [fmDiagMat_def, Matrix.mulVec_diagonal, fmDiagVec_apply, fmRVec_apply, div_mul_eq_mul_div]

/-- Sherman–Morrison capacitance denominator
`1 - ∑_i (η * y * s * a_i^2) / (1 + η * y * s * a_i^2)`. -/
def fmGammaDenom {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) : ℝ :=
  1 - ∑ i : Fin d, (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2)

/-- Unapplied defining formula for `fmGammaDenom`. -/
theorem fmGammaDenom_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η : ℝ) :
    fmGammaDenom a y η = fun s ↦
      1 - ∑ i : Fin d, (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2) := (rfl)

/-- Pointwise evaluation formula for `fmGammaDenom`. -/
@[simp] theorem fmGammaDenom_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmGammaDenom a y η s =
      1 - ∑ i : Fin d, (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2) := (rfl)

/-- Rank-one Sherman–Morrison scalar multiplier `γ = (y * s) / fmGammaDenom a y η s`. -/
def fmGamma {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) : ℝ :=
  (y * s) / fmGammaDenom a y η s

/-- Unapplied defining formula for `fmGamma`. -/
theorem fmGamma_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η : ℝ) :
    fmGamma a y η = fun s ↦ (y * s) / fmGammaDenom a y η s := (rfl)

/-- Pointwise evaluation formula for `fmGamma`. -/
@[simp] theorem fmGamma_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmGamma a y η s = (y * s) / fmGammaDenom a y η s := (rfl)

private lemma smul_kronecker_one_add_smul_one {d k : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (s μ : ℝ) :
    s • (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + μ • 1 =
      (s • M + μ • 1) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext ⟨i, r⟩ ⟨j, r'⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases hij : i = j <;> by_cases hrr : r = r' <;> simp [hij, hrr]

/-- Singularity counterexample showing that the spectral step-size condition
`η < 1 / max(‖a‖_∞^2, ‖a‖_2^2 - ‖a‖_∞^2)` does not guarantee positive definiteness or
invertibility of `s • fmTildeMat a y + η⁻¹ • 1`: at `a = (28, 17, 17)`, `y = 1`, `s = 1 ∈ [0, 1]`,
and `η = 1 / 833 < 1 / 784`, the denominator `fmGammaDenom a 1 (1 / 833) 1` equals `0`,
`1 • fmTildeMat a 1 + (1 / 833)⁻¹ • 1` is singular, and the Kronecker inverse-vector formula fails
for `k = 1`, `U = Matrix.of ![![8, 7, 7]]`. -/
theorem exists_fm_lemma12_singularity_counterexample :
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![28, 17, 17]
    let linfSq := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ a i ^ 2)
    let η : ℝ := 1 / 833
    let U : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![8, 7, 7]]
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < η ∧ η < 1 / max linfSq (‖a‖ ^ 2 - linfSq) ∧
      fmGammaDenom a 1 η 1 = 0 ∧
      ¬ IsUnit ((1 : ℝ) • fmTildeMat a 1 + η⁻¹ • 1) ∧
      ((1 : ℝ) • fmTildeMat a 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) + η⁻¹ • 1)⁻¹ *ᵥ U.vec ≠
        (U * (fmDiagMat a 1 η 1 +
          fmGamma a 1 η 1 • Matrix.vecMulVec (fmRVec a 1 η 1) (fmRVec a 1 η 1))).vec := by
  intro a linfSq η U
  obtain ⟨hlinf, hnorm, hmax, _⟩ := exists_fmTildeMat_eigenvalue_gt_literal_bound
  have hstep : η < 1 / max linfSq (‖a‖ ^ 2 - linfSq) := by
    change (1 / 833 : ℝ) < 1 / max linfSq (‖a‖ ^ 2 - linfSq); rw [hmax]; norm_num
  have hdenom : fmGammaDenom a 1 η 1 = 0 := by
    simp [fmGammaDenom_apply, Fin.sum_univ_three, a, η]; norm_num
  let v : Fin 3 → ℝ := ![8, 7, 7]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := (1 : ℝ) • fmTildeMat a 1 + η⁻¹ • 1
  have hv_mv : A₁ *ᵥ v = 0 := by
    have h1 := fmTildeMat_counterexample_mulVec 1
    dsimp only [A₁, a, v] at h1 ⊢
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, one_smul, h1, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [η]
  have hnot_unit : ¬ IsUnit A₁ := by
    intro hu
    have hdet : IsUnit A₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hv0 : v = 0 := by
      calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (A₁⁻¹ * A₁) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdet]
        _ = A₁⁻¹ *ᵥ (A₁ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv_mv, Matrix.mulVec_zero]
    have h8 := congrFun hv0 0; norm_num [v] at h8
  have hneq :
      ((1 : ℝ) • fmTildeMat a 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) + η⁻¹ • 1)⁻¹ *ᵥ U.vec ≠
        (U * (fmDiagMat a 1 η 1 +
          fmGamma a 1 η 1 • Matrix.vecMulVec (fmRVec a 1 η 1) (fmRVec a 1 η 1))).vec := by
    let K := (1 : ℝ) • fmTildeMat a 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) + η⁻¹ • 1
    have hK_mv : K *ᵥ U.vec = 0 := by
      have hK1 : K = A₁ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        smul_kronecker_one_add_smul_one (fmTildeMat a 1) 1 η⁻¹
      have hsym : A₁ᵀ = A₁ := by
        have hT : (fmTildeMat a 1)ᵀ = fmTildeMat a 1 := isSymm_fmTildeMat a 1
        dsimp only [A₁]; simp [hT]
      rw [hK1, kronecker_one_mulVec_vec, hsym]
      have hU : U * A₁ = 0 := by
        ext r i; rw [Fin.eq_zero r]
        fin_cases i <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, U, A₁, fmTildeMat_apply, a, η] <;> norm_num
      rw [hU]; rfl
    have hK_not_unit : ¬ IsUnit K.det := by
      intro hdet
      have hU0 : U.vec = 0 := by
        calc U.vec = 1 *ᵥ U.vec := (Matrix.one_mulVec _).symm
          _ = (K⁻¹ * K) *ᵥ U.vec := by rw [Matrix.nonsing_inv_mul K hdet]
          _ = K⁻¹ *ᵥ (K *ᵥ U.vec) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hK_mv, Matrix.mulVec_zero]
      have h8 := congrFun hU0 (0, 0); simp [U, Matrix.vec] at h8
    have hK_inv : K⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit K hK_not_unit
    intro heq
    have h0 := congrFun heq (0, 0)
    change (K⁻¹ *ᵥ U.vec) (0, 0) = _ at h0
    rw [hK_inv, Matrix.zero_mulVec, Pi.zero_apply] at h0
    have hgamma0 : fmGamma a 1 η 1 = 0 := by rw [fmGamma_apply, hdenom, div_zero]
    rw [hgamma0, zero_smul, add_zero] at h0
    simp [Matrix.vec, Matrix.mul_apply, fmDiagMat_apply, fmDiagVec_apply, U, a, η] at h0
    norm_num at h0
  exact ⟨⟨zero_le_one, le_rfl⟩, by dsimp [η]; positivity, hstep, hdenom, hnot_unit, hneq⟩

/-- Under positive definiteness of `s • fmTildeMat a y + η⁻¹ • 1`, `0 < η`, and positive diagonal
denominators `0 < 1 + η * y * s * a_i^2`, the Sherman–Morrison denominator `fmGammaDenom a y η s`
is strictly positive. -/
theorem fmGammaDenom_pos {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ}
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η) :
    0 < fmGammaDenom a y η s := by
  by_cases ha0 : ∀ i : Fin d, a i = 0
  · rw [fmGammaDenom_apply]
    have hsum0 : (∑ i : Fin d, (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [ha0 i]
    linarith
  push Not at ha0; obtain ⟨i₀, hi₀⟩ := ha0
  let r := fmRVec a y η s
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    have h1 := congrFun hr0 i₀
    simp only [r, fmRVec_apply, Pi.zero_apply, div_eq_zero_iff] at h1
    exact h1.elim (mul_ne_zero hη.ne' hi₀) (hdiag i₀).ne'
  have hMr : (s • fmTildeMat a y + η⁻¹ • 1) *ᵥ r = fmGammaDenom a y η s • a.ofLp := by
    ext i
    have hrow : ((s • fmTildeMat a y + η⁻¹ • 1) *ᵥ r) i =
        ((1 + η * y * s * a i ^ 2) / η) * r i - (y * s) * a i * (∑ j : Fin d, a j * r j) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        fmTildeMat_apply]
      have hsplit : (∑ j : Fin d, (if i = j then 0 else -y * a i * a j) * r j) =
          (∑ j : Fin d, (-y * a i * a j) * r j) - (-y * a i * a i) * r i := by
        have h1 (j : Fin d) : (if i = j then 0 else -y * a i * a j) * r j =
            (-y * a i * a j) * r j - (if i = j then (-y * a i * a i) * r i else 0) := by
          split_ifs with h <;> [subst h; skip] <;> ring
        simp_rw [h1, Finset.sum_sub_distrib]; simp
      have hsum2 : (∑ j : Fin d, (-y * a i * a j) * r j) =
          -y * (a i * ∑ j : Fin d, a j * r j) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, hsum2]; field_simp [hη.ne']; ring
    have hdiag_cancel : ((1 + η * y * s * a i ^ 2) / η) * r i = a i := by
      dsimp only [r]; rw [fmRVec_apply]; have hd := (hdiag i).ne'; field_simp [hη.ne', hd]
    have hdot : (y * s) * (∑ j : Fin d, a j * r j) =
        ∑ j : Fin d, (η * y * s * a j ^ 2) / (1 + η * y * s * a j ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [r]; rw [fmRVec_apply]; ring
    rw [hrow, hdiag_cancel]
    calc a i - y * s * a i * (∑ j : Fin d, a j * r j)
        = (1 - (y * s) * ∑ j : Fin d, a j * r j) * a i := by ring
      _ = fmGammaDenom a y η s * a i := by rw [hdot, ← fmGammaDenom_apply]
  have hp := hM.dotProduct_mulVec_pos hr_ne
  rw [hMr, star_trivial, dotProduct_smul, smul_eq_mul] at hp
  have hra_pos : 0 < r ⬝ᵥ a.ofLp := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · dsimp only [r]; rw [fmRVec_apply, div_mul_eq_mul_div]
      exact div_nonneg (by nlinarith [sq_nonneg (a j)]) (hdiag j).le
    · dsimp only [r]
      rw [fmRVec_apply, div_mul_eq_mul_div, show η * a i₀ * a i₀ = η * a i₀ ^ 2 by ring]
      exact div_pos (mul_pos hη (sq_pos_of_ne_zero hi₀)) (hdiag i₀)
  exact pos_of_mul_pos_left hp hra_pos.le

/-- Explicit Sherman–Morrison inverse of `s • fmTildeMat a y + η⁻¹ • 1`:
`D + γ • (r rᵀ)`. -/
theorem smul_fmTildeMat_add_inv_one_inv {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ}
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η) :
    (s • fmTildeMat a y + η⁻¹ • 1)⁻¹ =
      fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s) := by
  let d₀ : Fin d → ℝ := fun i ↦ (1 + η * y * s * a i ^ 2) / η
  let M₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal d₀
  have hM₀_mul : M₀ * fmDiagMat a y η s = 1 := by
    dsimp only [M₀]; rw [fmDiagMat_def, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d₀, fmDiagVec_apply]
      have hd := (hdiag i).ne'; field_simp [hη.ne', hd]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hM₀_mul_L : fmDiagMat a y η s * M₀ = 1 := by
    dsimp only [M₀]; rw [fmDiagMat_def, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d₀, fmDiagVec_apply]
      have hd := (hdiag i).ne'; field_simp [hη.ne', hd]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hM₀_unit : IsUnit M₀ := ⟨⟨M₀, fmDiagMat a y η s, hM₀_mul, hM₀_mul_L⟩, rfl⟩
  have hM₀_inv : M₀⁻¹ = fmDiagMat a y η s := by
    have hdet : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det M₀).mp hM₀_unit
    calc M₀⁻¹ = M₀⁻¹ * (M₀ * fmDiagMat a y η s) := by rw [hM₀_mul, mul_one]
      _ = (M₀⁻¹ * M₀) * fmDiagMat a y η s := by rw [Matrix.mul_assoc]
      _ = fmDiagMat a y η s := by rw [Matrix.nonsing_inv_mul M₀ hdet, one_mul]
  have hdecomp : s • fmTildeMat a y + η⁻¹ • 1 =
      M₀ + (-(y * s)) • Matrix.vecMulVec a.ofLp a.ofLp := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, fmTildeMat_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, M₀, Matrix.diagonal_apply, d₀, smul_eq_mul]
    split_ifs with hij
    · subst hij; field_simp [hη.ne']; ring
    · ring
  have hcap : 1 + (-(y * s)) * (a.ofLp ⬝ᵥ (M₀⁻¹ *ᵥ a.ofLp)) = fmGammaDenom a y η s := by
    rw [hM₀_inv, fmDiagMat_mulVec_eq_fmRVec, fmGammaDenom_apply, dotProduct]
    have hsum : (-(y * s)) * (∑ i : Fin d, a i * fmRVec a y η s i) =
        -(∑ i : Fin d, (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2)) := by
      rw [neg_mul, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [fmRVec_apply]; ring)
    linarith
  have hcap_ne : 1 + (-(y * s)) * (a.ofLp ⬝ᵥ (M₀⁻¹ *ᵥ a.ofLp)) ≠ 0 := by
    rw [hcap]; exact (fmGammaDenom_pos hM hdiag hη).ne'
  have hvec_L : a.ofLp ᵥ* M₀⁻¹ = fmRVec a y η s := by
    rw [hM₀_inv]
    have hsym : (fmDiagMat a y η s)ᵀ = fmDiagMat a y η s := by
      rw [fmDiagMat_def]; exact Matrix.isSymm_diagonal _
    rw [← Matrix.mulVec_transpose, hsym, fmDiagMat_mulVec_eq_fmRVec]
  rw [hdecomp, Matrix.sherman_morrison_inv_add_smul_vecMulVec hM₀_unit (-(y * s)) hcap_ne,
    hcap, hvec_L, hM₀_inv, fmDiagMat_mulVec_eq_fmRVec]
  have hneg : -(-(y * s) / fmGammaDenom a y η s) = fmGamma a y η s := by
    rw [fmGamma_apply]; ring
  rw [sub_eq_add_neg, ← neg_smul, hneg]

/-- Kronecker–Sherman–Morrison inverse-vector identity: under positive definiteness of
`s • fmTildeMat a y + η⁻¹ • 1`, `0 < η`, and positive diagonal denominators
`0 < 1 + η * y * s * a i ^ 2`, for any matrix `U : Matrix (Fin k) (Fin d) ℝ`,
`(s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + η⁻¹ • 1)⁻¹ *ᵥ U.vec =`
`(U * (D + γ • r rᵀ)).vec`. -/
theorem fm_kronecker_inv_mulVec_vec {d k : ℕ} {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ}
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η)
    (U : Matrix (Fin k) (Fin d) ℝ) :
    (s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + η⁻¹ • 1)⁻¹ *ᵥ U.vec =
      (U * (fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))).vec := by
  have hinv := (kronecker_inv hM.isUnit
    (isUnit_one : IsUnit (1 : Matrix (Fin k) (Fin k) ℝ))).2
  rw [smul_kronecker_one_add_smul_one (fmTildeMat a y) s η⁻¹, hinv, inv_one,
    kronecker_one_mulVec_vec, smul_fmTildeMat_add_inv_one_inv hM hdiag hη]
  have hsym : (fmDiagMat a y η s +
      fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))ᵀ =
        fmDiagMat a y η s +
          fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, fmDiagMat_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, zero_add]; ring
  rw [hsym]

/-- General-input step-size corollary of `fm_kronecker_inv_mulVec_vec`: holds for all
`s ∈ Set.Icc (0 : ℝ) 1`, `y ∈ {-1, 1}`, `0 < η`, and `η * fmSpectralBound a < 1`. -/
theorem fm_kronecker_inv_mulVec_vec_of_fmSpectralBound {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {y η s : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η * fmSpectralBound a < 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix (Fin k) (Fin d) ℝ) :
    (s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + η⁻¹ • 1)⁻¹ *ᵥ U.vec =
      (U * (fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))).vec := by
  obtain ⟨hM, _, hdiag⟩ := posDef_fmTildeMat_and_fmQuadMat_of_fmSpectralBound k a hη hy hstep
    ⟨by linarith [hs.1], hs.2⟩
  exact fm_kronecker_inv_mulVec_vec hM hdiag hη U

/-- Feature-indicator (`a_i ∈ {0, 1}`) step-size corollary of `fm_kronecker_inv_mulVec_vec`:
holds for all `s ∈ Set.Icc (0 : ℝ) 1`, `y ∈ {-1, 1}`, `0 < η`, and
`η * max 1 (EuclideanSpace.l0Norm a - 1) < 1`. -/
theorem fm_kronecker_inv_mulVec_vec_of_zero_or_one {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    {y η s : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η * max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) < 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix (Fin k) (Fin d) ℝ) :
    (s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + η⁻¹ • 1)⁻¹ *ᵥ U.vec =
      (U * (fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))).vec := by
  obtain ⟨hM, _, hdiag⟩ := posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one k ha hη hy hstep
    ⟨by linarith [hs.1], hs.2⟩
  exact fm_kronecker_inv_mulVec_vec hM hdiag hη U

end FMEfficientInverse

/-! ### Block inverse, sparse-support oracle decomposition, and FM CTR proximal recovery -/

section FMSparseOracleAndRecovery

/-- Efficient linear-time action of `(s • fmQuadMat a y k + η⁻¹ • 1)⁻¹` on any concatenated
vector `z` decomposed via `fmParamEquiv d k` into `(z₀, z_w, Z_vecs)`. -/
theorem fmParamEquiv_smul_fmQuadMat_inv_apply {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ}
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η)
    (z : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let pz := fmParamEquiv d k z
    fmParamEquiv d k ((s • fmQuadMat a y k + η⁻¹ • 1)⁻¹.toEuclideanLin z) =
      (η * pz.1, η • pz.2.1,
       pz.2.2 * (fmDiagMat a y η s +
         fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) := by
  intro pz
  have hK_unit : IsUnit (s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + η⁻¹ • 1) := by
    rw [smul_kronecker_one_add_smul_one (fmTildeMat a y) s η⁻¹]
    exact (kronecker_inv hM.isUnit (isUnit_one : IsUnit (1 : Matrix (Fin k) (Fin k) ℝ))).1
  obtain ⟨_, hsol⟩ := fmParamEquiv_smul_fmQuadMat_add_smul_one_inv a y s (inv_ne_zero hη.ne')
    hK_unit z
  rw [hsol, inv_inv, fm_kronecker_inv_mulVec_vec hM hdiag hη pz.2.2]
  rfl

/-- Closed-form decomposition of the inner primal minimizer
`quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η s` into
`(w₀ₜ + η * s * y, wₜ + (η * s * y) • a, Vₜ * ((1 / η) • (D + γ • r rᵀ)))`. -/
theorem fmParamEquiv_quadPrimalSol_eq {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ}
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let px := fmParamEquiv d k xₜ
    fmParamEquiv d k (quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η s) =
      (px.1 + η * s * y, px.2.1 + (η * s * y) • a,
       px.2.2 * ((1 / η) • (fmDiagMat a y η s +
         fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s)))) := by
  intro px
  rw [quadPrimalSol_apply, fmParamEquiv_smul_fmQuadMat_inv_apply hM hdiag hη]
  have hz : fmParamEquiv d k (η⁻¹ • xₜ - s • fmQuadLin a y k) =
      (η⁻¹ * px.1 + s * y, η⁻¹ • px.2.1 + (s * y) • a, η⁻¹ • px.2.2) := by
    rw [map_sub, map_smul, map_smul, fmParamEquiv_fmQuadLin]
    ext
    · dsimp only [px]; simp
    · rename_i i; dsimp only [px]; simp; ring
    · rename_i r i; dsimp only [px]; simp
  rw [hz]
  dsimp only
  rw [Matrix.smul_mul, ← Matrix.mul_smul, one_div]
  ext
  · dsimp only; field_simp [hη.ne']
  · rename_i i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hη.ne']
  · rfl

/-- Sparse-support reduction of `fmGammaDenom`: zero coordinates of `a` contribute `0` to the sum,
so `fmGammaDenom` sums only over `fmSupport a`. -/
theorem fmGammaDenom_eq_sum_fmSupport {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    fmGammaDenom a y η s =
      1 - ∑ i ∈ fmSupport a, (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2) := by
  rw [fmGammaDenom_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ a i ≠ 0)]
  have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ a i ≠ 0),
      (η * y * s * a i ^ 2) / (1 + η * y * s * a i ^ 2)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
  rw [hz, add_zero, fmSupport_def]

/-- Inactive-feature (`i ∉ fmSupport a`) invariance of `solve_system`: when `a i = 0` and `η ≠ 0`,
`fmDiagVec a y η s i = η`, `fmRVec a y η s i = 0`, the linear weight update leaves coordinate `i`
equal to `wₜ i`, and column `i` of the latent update equals column `i` of `Vₜ` (independent of
`s`). -/
theorem fm_solve_system_notMem_fmSupport {d k : ℕ}
    (a wₜ : EuclideanSpace ℝ (Fin d)) (Vₜ : Matrix (Fin k) (Fin d) ℝ)
    (y s : ℝ) {η : ℝ} (hη : η ≠ 0) {i : Fin d} (hi : i ∉ fmSupport a) :
    fmDiagVec a y η s i = η ∧
      fmRVec a y η s i = 0 ∧
      (wₜ + (η * s * y) • a) i = wₜ i ∧
      ∀ r : Fin k,
        (Vₜ * ((1 / η) • (fmDiagMat a y η s +
          fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s)))) r i =
            Vₜ r i := by
  have hai : a i = 0 := not_not.mp ((mem_fmSupport_iff a i).not.mp hi)
  have hD : fmDiagVec a y η s i = η := by simp [fmDiagVec_apply, hai]
  have hR : fmRVec a y η s i = 0 := by simp [fmRVec_apply, hai]
  refine ⟨hD, hR, by simp [hai], fun r ↦ ?_⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, fmDiagMat_apply,
    Matrix.vecMulVec_apply, hR, mul_zero, add_zero, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, hD, one_div, inv_mul_cancel₀ hη, mul_one]
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Active-feature (`i ∈ fmSupport a`) formula matching `FMCTR.solve_system_masked`: column `i`
depends only on columns of `Vₜ` in `fmSupport a`. -/
theorem fm_solve_system_mem_fmSupport {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (Vₜ : Matrix (Fin k) (Fin d) ℝ)
    (y η s : ℝ) (r : Fin k) (i : Fin d) :
    (Vₜ * ((1 / η) • (fmDiagMat a y η s +
      fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s)))) r i =
        (1 / η) * Vₜ r i * fmDiagVec a y η s i +
          fmGamma a y η s *
            ((∑ j ∈ fmSupport a, (1 / η) * Vₜ r j * fmRVec a y η s j) * fmRVec a y η s i) := by
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, fmDiagMat_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have hsplit : (∑ j : Fin d, Vₜ r j *
      ((1 / η) * ((if j = i then fmDiagVec a y η s j else 0) +
        fmGamma a y η s * (fmRVec a y η s j * fmRVec a y η s i)))) =
      (∑ j : Fin d, Vₜ r j * ((1 / η) * (if j = i then fmDiagVec a y η s j else 0))) +
        fmGamma a y η s * ((∑ j : Fin d, (1 / η) * Vₜ r j * fmRVec a y η s j) *
          fmRVec a y η s i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]; congr 1
  · rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · congr 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ a j ≠ 0)]
    have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ a j ≠ 0),
        (1 / η) * Vₜ r j * fmRVec a y η s j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [fmRVec_apply, hj]
    rw [hz, add_zero, fmSupport_def]

/-- Biases-and-vectors decomposition and sparse-support (`S = fmSupport a`) decomposition of
`φ(s) = ⟪z, (s • fmQuadMat a y k + η⁻¹ • 1)⁻¹ z⟫` for `z = η⁻¹ • xₜ - s • fmQuadLin a y k`,
isolating the `s`-independent constant sum over `Sᶜ`. -/
theorem fm_phi_decomposed_sparse {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ}
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let px := fmParamEquiv d k xₜ
    let w₀ₜ := px.1
    let wₜ := px.2.1
    let Vₜ := px.2.2
    let z := η⁻¹ • xₜ - s • fmQuadLin a y k
    let Z_vecs := η⁻¹ • Vₜ
    let S := fmSupport a
    ⟪z, (s • fmQuadMat a y k + η⁻¹ • 1)⁻¹.toEuclideanLin z⟫ =
      (1 / η) * (w₀ₜ + η * s * y) ^ 2 +
        (∑ i ∈ S, (1 / η) * (wₜ i + η * s * y * a i) ^ 2) +
        (∑ i ∈ S, ∑ r : Fin k, Z_vecs r i *
          (Z_vecs * (fmDiagMat a y η s +
            fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i) +
        ∑ i ∈ Sᶜ, ((1 / η) * wₜ i ^ 2 + (1 / η) * ∑ r : Fin k, Vₜ r i ^ 2) := by
  intro px w₀ₜ wₜ Vₜ z Z_vecs S
  have hsol : fmParamEquiv d k ((s • fmQuadMat a y k + η⁻¹ • 1)⁻¹.toEuclideanLin z) =
      (w₀ₜ + η * s * y, wₜ + (η * s * y) • a,
       Z_vecs * (fmDiagMat a y η s +
         fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) := by
    have h1 := fmParamEquiv_quadPrimalSol_eq hM hdiag hη xₜ
    dsimp only at h1; rw [quadPrimalSol_apply] at h1
    dsimp only [z, w₀ₜ, wₜ, Vₜ, px, Z_vecs]
    rw [h1, Matrix.smul_mul, ← Matrix.mul_smul, one_div]
  have hz_eq : fmParamEquiv d k z =
      (η⁻¹ * w₀ₜ + s * y, η⁻¹ • wₜ + (s * y) • a, Z_vecs) := by
    dsimp only [z, w₀ₜ, wₜ, Vₜ, px, Z_vecs]
    rw [map_sub, map_smul, map_smul, fmParamEquiv_fmQuadLin]
    ext
    · simp
    · rename_i i; simp; ring
    · rename_i r i; simp
  rw [inner_eq_of_fmParamEquiv z ((s • fmQuadMat a y k + η⁻¹ • 1)⁻¹.toEuclideanLin z),
    hz_eq, hsol]
  dsimp only
  have h0 : (η⁻¹ * w₀ₜ + s * y) * (w₀ₜ + η * s * y) = (1 / η) * (w₀ₜ + η * s * y) ^ 2 := by
    field_simp [hη.ne']
  have hw_full : ⟪η⁻¹ • wₜ + (s * y) • a, wₜ + (η * s * y) • a⟫ =
      (∑ i ∈ S, (1 / η) * (wₜ i + η * s * y * a i) ^ 2) +
        ∑ i ∈ Sᶜ, (1 / η) * wₜ i ^ 2 := by
    rw [PiLp.inner_apply, ← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      field_simp [hη.ne']
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a i = 0 := not_not.mp ((mem_fmSupport_iff a i).not.mp (Finset.mem_compl.mp hi))
      simp only [PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        hai, mul_zero, add_zero]
      field_simp [hη.ne']
  have hV_full : (∑ i : Fin d, ∑ r : Fin k, Z_vecs r i *
      (Z_vecs * (fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i) =
      (∑ i ∈ S, ∑ r : Fin k, Z_vecs r i *
        (Z_vecs * (fmDiagMat a y η s +
          fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i) +
      ∑ i ∈ Sᶜ, (1 / η) * ∑ r : Fin k, Vₜ r i ^ 2 := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : i ∉ fmSupport a := Finset.mem_compl.mp hi
    have hcol := (fm_solve_system_notMem_fmSupport a wₜ Vₜ y s hη.ne' hi_not).2.2.2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hZr : (Z_vecs * (fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i =
          Vₜ r i := by
      dsimp only [Z_vecs]
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← one_div]
      exact hcol r
    rw [hZr]
    dsimp only [Z_vecs]
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hη.ne']
  rw [h0, hw_full, hV_full, Finset.sum_add_distrib]
  ring

/-- Sparse `O(nnz(a) * k)` dual quadratic oracle `FMCTR.dual_eval` evaluating only active features
`i ∈ fmSupport a`. -/
def fmDualEval {d k : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) (η s : ℝ) : ℝ :=
  let px := fmParamEquiv d k xₜ;
  let Z_vecs := η⁻¹ • px.2.2;
  -(1 / 2) * ((1 / η) * (px.1 + η * s * y) ^ 2 +
    (∑ i ∈ fmSupport a, (1 / η) * (px.2.1 i + η * s * y * a i) ^ 2) +
    ∑ i ∈ fmSupport a, ∑ r : Fin k, Z_vecs r i *
      (Z_vecs * (fmDiagMat a y η s +
        fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i)

/-- Unapplied defining formula for `fmDualEval`. -/
theorem fmDualEval_def {d k : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) (η : ℝ) :
    fmDualEval a y xₜ η = fun s ↦
      let px := fmParamEquiv d k xₜ;
      let Z_vecs := η⁻¹ • px.2.2;
      -(1 / 2) * ((1 / η) * (px.1 + η * s * y) ^ 2 +
        (∑ i ∈ fmSupport a, (1 / η) * (px.2.1 i + η * s * y * a i) ^ 2) +
        ∑ i ∈ fmSupport a, ∑ r : Fin k, Z_vecs r i *
          (Z_vecs * (fmDiagMat a y η s +
            fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i) :=
  (rfl)

/-- Pointwise evaluation formula for `fmDualEval`. -/
@[simp] theorem fmDualEval_apply {d k : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) (η s : ℝ) :
    fmDualEval a y xₜ η s =
      let px := fmParamEquiv d k xₜ;
      let Z_vecs := η⁻¹ • px.2.2;
      -(1 / 2) * ((1 / η) * (px.1 + η * s * y) ^ 2 +
        (∑ i ∈ fmSupport a, (1 / η) * (px.2.1 i + η * s * y * a i) ^ 2) +
        ∑ i ∈ fmSupport a, ∑ r : Fin k, Z_vecs r i *
          (Z_vecs * (fmDiagMat a y η s +
            fmGamma a y η s • Matrix.vecMulVec (fmRVec a y η s) (fmRVec a y η s))) r i) :=
  (rfl)

/-- Additive constant `(1 / (2 * η)) * (w₀ₜ^2 + ∑_{i ∈ fmSupport a} (w_{t,i}^2 + ∑_r V_{t,r,i}^2))`
separating `quadDualReal` from `fmDualEval(s) - h*(s)`, completely independent of `s`. -/
def fmDualConst {d k : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) (η : ℝ) : ℝ :=
  (1 / (2 * η)) * ‖xₜ‖ ^ 2 -
    (1 / 2) * ∑ i ∈ (fmSupport a)ᶜ,
      ((1 / η) * (fmParamEquiv d k xₜ).2.1 i ^ 2 +
        (1 / η) * ∑ r : Fin k, (fmParamEquiv d k xₜ).2.2 r i ^ 2)

/-- Unapplied defining formula for `fmDualConst`. -/
theorem fmDualConst_def {d k : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    fmDualConst a xₜ = fun η ↦
      (1 / (2 * η)) * ‖xₜ‖ ^ 2 -
        (1 / 2) * ∑ i ∈ (fmSupport a)ᶜ,
          ((1 / η) * (fmParamEquiv d k xₜ).2.1 i ^ 2 +
            (1 / η) * ∑ r : Fin k, (fmParamEquiv d k xₜ).2.2 r i ^ 2) := (rfl)

/-- Pointwise evaluation formula for `fmDualConst`. -/
@[simp] theorem fmDualConst_apply {d k : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) (η : ℝ) :
    fmDualConst a xₜ η =
      (1 / (2 * η)) * ‖xₜ‖ ^ 2 -
        (1 / 2) * ∑ i ∈ (fmSupport a)ᶜ,
          ((1 / η) * (fmParamEquiv d k xₜ).2.1 i ^ 2 +
            (1 / η) * ∑ r : Fin k, (fmParamEquiv d k xₜ).2.2 r i ^ 2) := (rfl)

/-- Exact identity between `quadDualReal` for the FM CTR logistic model and the sparse dual
objective `fmDualEval a y xₜ η s + Real.binEntropy s` plus the `s`-independent constant
`fmDualConst a xₜ η`. -/
theorem quadDualReal_fmCTR_eq_fmDualEval_add_const {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) (hη : 0 < η)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    quadDualReal (fun z ↦ (Real.softplus z : EReal)) (fmQuadMat a y k) (fmQuadLin a y k)
        xₜ 0 η s =
      (fmDualEval a y xₜ η s + Real.binEntropy s) + fmDualConst a xₜ η := by
  rw [quadDualReal_apply, mul_zero, add_zero, fenchelConjugate_softplus,
    TauCeti.erealIndicator_of_mem hs, add_zero, EReal.toReal_coe,
    fm_phi_decomposed_sparse hM hdiag hη xₜ, fmDualEval_apply, fmDualConst_apply]
  dsimp only
  ring

/-- End-to-end FM CTR dual equivalence and unique primal proximal recovery: maximizing the sparse
dual objective `s ↦ fmDualEval a y xₜ η s + Real.binEntropy s` on `Set.Icc (0 : ℝ) 1` has the
exact same maximizers as `quadDualReal`, admits a unique maximizer `sStar` lying strictly in the
open interval `Set.Ioo (0 : ℝ) 1`, and recovers via `quadPrimalSol` (and the sparse `FMCTR` update)
the unique global minimizer of the FM CTR proximal objective
`x ↦ Real.softplus (-y * fmInference w₀ w a V) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2`. -/
theorem fmCTR_sparse_dual_and_unique_primal_minimizer {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y η : ℝ} (hη : 0 < η)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s • fmTildeMat a y + η⁻¹ • 1).PosDef)
    (hdiag : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let hE : ℝ → EReal := fun z ↦ (Real.softplus z : EReal)
    let qFull := quadDualReal hE (fmQuadMat a y k) (fmQuadLin a y k) xₜ 0 η
    let qSparse := fun s : ℝ ↦ fmDualEval a y xₜ η s + Real.binEntropy s
    let proxObj := fun x : EuclideanSpace ℝ (Fin (1 + d + d * k)) ↦
      Real.softplus (-y * fmInference (fmParamEquiv d k x).1 (fmParamEquiv d k x).2.1 a
        (fmParamEquiv d k x).2.2) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2
    (∀ sStar ∈ Set.Icc (0 : ℝ) 1, IsMaxOn qSparse (Set.Icc 0 1) sStar ↔
      IsMaxOn qFull (Set.Icc 0 1) sStar) ∧
    (∃! sStar, sStar ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn qSparse (Set.Icc 0 1) sStar) ∧
    ∀ sStar ∈ Set.Icc (0 : ℝ) 1, IsMaxOn qSparse (Set.Icc 0 1) sStar →
      sStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMinOn proxObj Set.univ (quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar) ∧
      ∀ x, IsMinOn proxObj Set.univ x →
        x = quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar := by
  intro hE qFull qSparse proxObj
  have hS_eq : {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤} = Set.Icc (0 : ℝ) 1 := by
    ext s
    change TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤ ↔ s ∈ Set.Icc (0 : ℝ) 1
    dsimp only [hE]; rw [fenchelConjugate_softplus]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [TauCeti.erealIndicator_of_mem hs, add_zero]
      exact ⟨fun _ ↦ hs, fun _ ↦ EReal.coe_ne_top _⟩
    · rw [TauCeti.erealIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp [hs]
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, qFull s = qSparse s + fmDualConst a xₜ η :=
    fun s hs ↦ quadDualReal_fmCTR_eq_fmDualEval_add_const hs (hM s hs) (hdiag s hs) hη xₜ
  have hmax_iff : ∀ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn qSparse (Set.Icc 0 1) sStar ↔ IsMaxOn qFull (Set.Icc 0 1) sStar := by
    intro sStar hsStar
    simp only [isMaxOn_iff]
    refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
    · rw [hdiff s hs, hdiff sStar hsStar]; linarith [h s hs]
    · have h1 := h s hs; rw [hdiff s hs, hdiff sStar hsStar] at h1; linarith
  have hlip1 : ∀ w z, |Real.softplus w - Real.softplus z| ≤ 1 * |w - z| := by
    intro w z; rw [one_mul]; exact Real.abs_softplus_sub_le w z
  have hpos_dom : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤ →
      (s • fmQuadMat a y k + η⁻¹ • 1).PosDef := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := hS_eq ▸ hs
    exact posDef_smul_fmQuadMat_add_inv_one_of_posDef hη (hM s hs_mem)
  have hmain := quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal Real.convexOn_softplus
    hlip1 (A := fmQuadMat a y k) (fmQuadLin a y k) xₜ 0 hη hpos_dom
  dsimp only at hmain
  rw [hS_eq] at hmain
  obtain ⟨⟨s₀, hs₀_mem, hs₀_max_full⟩, hrec⟩ := hmain
  have hprox_eq : (fun x ↦ Real.softplus (quadForm (fmQuadMat a y k) (fmQuadLin a y k) 0 x) +
      (1 / (2 * η)) * ‖x - xₜ‖ ^ 2) = proxObj := by
    ext x; dsimp only [proxObj]; rw [quadForm_fmQuadMat_eq_neg_mul_fmInference]
  have hs_ioo_and_uniq : ∀ sStar ∈ Set.Icc (0 : ℝ) 1, IsMaxOn qFull (Set.Icc 0 1) sStar →
      sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ sStar = s₀ := by
    intro sStar hsStar hsStar_max
    obtain ⟨hsad_sStar, _, huniq_sStar, _⟩ := hrec sStar hsStar hsStar_max
    obtain ⟨hsad_s₀, hmin_s₀, _, _⟩ := hrec s₀ hs₀_mem hs₀_max_full
    set xStar := quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η s₀
    have hx_eq : quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar = xStar :=
      (huniq_sStar xStar hmin_s₀).symm
    rw [hx_eq] at hsad_sStar
    set zStar := quadForm (fmQuadMat a y k) (fmQuadLin a y k) 0 xStar
    have hslice_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        quadSaddleReal hE (fmQuadMat a y k) (fmQuadLin a y k) xₜ 0 η xStar s =
          logisticDual 0 zStar s + (1 / (2 * η)) * ‖xStar - xₜ‖ ^ 2 := by
      intro s hs
      rw [quadSaddleReal_apply, logisticDual_apply]
      have hconj : (TauCeti.fenchelConjugate (innerₗ ℝ) hE s).toReal = -Real.binEntropy s := by
        dsimp only [hE]
        rw [fenchelConjugate_softplus, TauCeti.erealIndicator_of_mem hs, add_zero, EReal.toReal_coe]
      rw [hconj]; dsimp only [zStar]; ring
    have hmax_ld : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsSaddlePointOn Set.univ (Set.Icc 0 1)
          (quadSaddleReal hE (fmQuadMat a y k) (fmQuadLin a y k) xₜ 0 η) xStar t →
        IsMaxOn (logisticDual 0 zStar) (Set.Icc 0 1) t := by
      intro t ht hsad_t
      rw [isMaxOn_iff]
      intro s hs
      have h1 := hsad_t xStar (Set.mem_univ xStar) s hs
      rw [hslice_eq s hs, hslice_eq t ht] at h1
      linarith
    have hmax_t1 := hmax_ld sStar hsStar hsad_sStar
    have hmax_t0 := hmax_ld s₀ hs₀_mem hsad_s₀
    obtain ⟨sOpt, ⟨hsOpt_ioo, hsOpt_max⟩, _⟩ :=
      existsUnique_logisticDual_argmax (le_rfl : (0 : ℝ) ≤ 0) zStar
    have heq_opt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (logisticDual 0 zStar) (Set.Icc 0 1) t → t = sOpt := by
      intro t ht ht_max
      by_contra hne
      have hsOpt_icc : sOpt ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hsOpt_ioo
      have hsc := (strictConcaveOn_logisticDual (le_rfl : (0 : ℝ) ≤ 0) zStar).2
        ht hsOpt_icc hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      have hm_mem : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • sOpt ∈ Set.Icc (0 : ℝ) 1 :=
        (convex_Icc 0 1) ht hsOpt_icc (by norm_num) (by norm_num) (by norm_num)
      have hle1 := isMaxOn_iff.mp ht_max _ hm_mem
      have hle2 := isMaxOn_iff.mp hsOpt_max t ht
      simp only [smul_eq_mul] at hsc hle1
      linarith
    have hsStar_opt := heq_opt sStar hsStar hmax_t1
    have hs₀_opt := heq_opt s₀ hs₀_mem hmax_t0
    exact ⟨hsStar_opt ▸ hsOpt_ioo, hsStar_opt.trans hs₀_opt.symm⟩
  refine ⟨hmax_iff, ?_, fun sStar hsStar hsStar_sp ↦ ?_⟩
  · refine ⟨s₀, ⟨hs₀_mem, (hmax_iff s₀ hs₀_mem).mpr hs₀_max_full⟩,
      fun sStar ⟨hsStar, hsStar_sp⟩ ↦ ?_⟩
    exact (hs_ioo_and_uniq sStar hsStar ((hmax_iff sStar hsStar).mp hsStar_sp)).2
  · have hsStar_full := (hmax_iff sStar hsStar).mp hsStar_sp
    have hs_ioo := (hs_ioo_and_uniq sStar hsStar hsStar_full).1
    obtain ⟨_, hmin, huniq, _⟩ := hrec sStar hsStar hsStar_full
    rw [hprox_eq] at hmin huniq
    exact ⟨hs_ioo, hmin, huniq⟩

/-- General-input step-size corollary of `fmCTR_sparse_dual_and_unique_primal_minimizer` under
`0 < η`, `y ∈ {-1, 1}`, and `η * fmSpectralBound a < 1`. -/
theorem fmCTR_recovery_of_fmSpectralBound {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {y η : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η * fmSpectralBound a < 1)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let qSparse := fun s : ℝ ↦ fmDualEval a y xₜ η s + Real.binEntropy s
    let proxObj := fun x : EuclideanSpace ℝ (Fin (1 + d + d * k)) ↦
      Real.softplus (-y * fmInference (fmParamEquiv d k x).1 (fmParamEquiv d k x).2.1 a
        (fmParamEquiv d k x).2.2) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2
    ∃! sStar, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ IsMaxOn qSparse (Set.Icc 0 1) sStar ∧
      IsMinOn proxObj Set.univ (quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar) ∧
      ∀ x, IsMinOn proxObj Set.univ x →
        x = quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar := by
  intro qSparse proxObj
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s • fmTildeMat a y + η⁻¹ • 1).PosDef := fun s hs ↦
    (posDef_fmTildeMat_and_fmQuadMat_of_fmSpectralBound k a hη hy hstep
      ⟨by linarith [hs.1], hs.2⟩).1
  have hdiag : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2 :=
    fun s hs ↦ (posDef_fmTildeMat_and_fmQuadMat_of_fmSpectralBound k a hη hy hstep
      ⟨by linarith [hs.1], hs.2⟩).2.2
  obtain ⟨_, ⟨sStar, ⟨hs_icc, hs_max⟩, hs_uniq⟩, hrec⟩ :=
    fmCTR_sparse_dual_and_unique_primal_minimizer (k := k) hη hM hdiag xₜ
  obtain ⟨hs_ioo, hmin, huniq⟩ := hrec sStar hs_icc hs_max
  refine ⟨sStar, ⟨hs_ioo, hs_max, hmin, huniq⟩, fun t ⟨ht_ioo, ht_max, _, _⟩ ↦
    hs_uniq t ⟨Set.Ioo_subset_Icc_self ht_ioo, ht_max⟩⟩

/-- Feature-indicator (`a_i ∈ {0, 1}`) step-size corollary of
`fmCTR_sparse_dual_and_unique_primal_minimizer` under `0 < η`, `y ∈ {-1, 1}`, and
`η * max 1 (EuclideanSpace.l0Norm a - 1) < 1`. -/
theorem fmCTR_recovery_of_zero_or_one {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    {y η : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η * max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) < 1)
    (xₜ : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let qSparse := fun s : ℝ ↦ fmDualEval a y xₜ η s + Real.binEntropy s
    let proxObj := fun x : EuclideanSpace ℝ (Fin (1 + d + d * k)) ↦
      Real.softplus (-y * fmInference (fmParamEquiv d k x).1 (fmParamEquiv d k x).2.1 a
        (fmParamEquiv d k x).2.2) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2
    ∃! sStar, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ IsMaxOn qSparse (Set.Icc 0 1) sStar ∧
      IsMinOn proxObj Set.univ (quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar) ∧
      ∀ x, IsMinOn proxObj Set.univ x →
        x = quadPrimalSol (fmQuadMat a y k) (fmQuadLin a y k) xₜ η sStar := by
  intro qSparse proxObj
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s • fmTildeMat a y + η⁻¹ • 1).PosDef := fun s hs ↦
    (posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one k ha hη hy hstep
      ⟨by linarith [hs.1], hs.2⟩).1
  have hdiag : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2 :=
    fun s hs ↦ (posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one k ha hη hy hstep
      ⟨by linarith [hs.1], hs.2⟩).2.2
  obtain ⟨_, ⟨sStar, ⟨hs_icc, hs_max⟩, hs_uniq⟩, hrec⟩ :=
    fmCTR_sparse_dual_and_unique_primal_minimizer (k := k) hη hM hdiag xₜ
  obtain ⟨hs_ioo, hmin, huniq⟩ := hrec sStar hs_icc hs_max
  refine ⟨sStar, ⟨hs_ioo, hs_max, hmin, huniq⟩, fun t ⟨ht_ioo, ht_max, _, _⟩ ↦
    hs_uniq t ⟨Set.Ioo_subset_Icc_self ht_ioo, ht_max⟩⟩

end FMSparseOracleAndRecovery

end Papers.arxiv_2205_01457

end
