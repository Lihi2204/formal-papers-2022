module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01852.ConfluentArnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg

/-!
# Conditioning and Exact Least-Squares Equivalence Across All Four Regimes

Formalization under standard Lean axioms of Qiang Niu, Hui Zhang, and Youzhou Zhou,
*Confluent Vandermonde with Arnoldi* (`arXiv:2207.01852v1`, Section 1), covering:

1. **Conditioning & Pseudoinverse Formula**: Under non-breakdown of the confluent Arnoldi process,
   the scaled basis matrix `Q = confluentArnoldiQ x n ℓ` satisfies `Q.pinvCondNumber = 1`,
   `‖Q‖ = √m`, `‖Q.pinv‖ = (√m)⁻¹`, and `Q.pinv = (m : 𝕜)⁻¹ • Qᴴ`.
2. **All Four Fitting & Evaluation Regimes**: Exact monomial-coordinate, evaluation-vector, and
   polynomial equivalence across Regime 1 (`polyfitAh` + `polyvalAh`), Regime 2 (`polyfitA` +
   `polyvalAh`), Regime 3 (`(1, 0, 1)`), and Regime 4 (`(0, 1, 1)`).
3. **Normal-Equations & Variational Least-Squares Equivalence**: Equivalence of
   `Matrix.IsLeastSquaresSol` with degree-bounded Hermite residual minimization and unique
   polynomial characterization of `polyfitArnoldiCoeff`.

## Main declarations

- Coefficients: `polyfitConfluentCoeff`, `polyfitArnoldiCoeff`.
- Conditioning: `isUnitaryCols_arnoldiQ_confluentKrylovOp`, `pinv_confluentArnoldiQ`,
  `l2_opNorm_confluentArnoldiQ`, `l2_opNorm_pinv_confluentArnoldiQ`,
  `pinvCondNumber_confluentArnoldiQ`, `polyfitArnoldiCoeff_self_eq_pinv_confluentArnoldiQ`,
  `polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec`.
- Four regimes: `polyfitConfluentCoeff_eq_arnoldiToMonomialMatrix_mulVec`,
  `confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq`, `regime1_polyfitAh_polyvalAh_eq`,
  `regime2_polyfitA_polyvalAh_eq`, `regime3_hermiteBasis_valueFit_hermiteEval_eq`,
  `regime4_valueBasis_hermiteFit_hermiteEval_eq`, `regime1_eq_regime4_poly_and_eval`.
- Variational characterization: `isLeastSquaresSol_polyfitArnoldiCoeff`,
  `isLeastSquaresSol_confluentEvalMatrix_iff_sum_sq`,
  `polyfitArnoldiCoeff_minimizes_hermite_residual`,
  `existsUnique_min_hermite_residual_polyfitArnoldi`.

## Source correspondence & formalization notes

- `vand.tex` (`arXiv:2207.01852v1`): Section 1 (lines 145–195).
- Formalization notes: None.
-/

public section

open scoped Matrix ComplexOrder
open Polynomial

namespace Papers.arxiv_2207_01852

section LeastSquaresRegimes

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Monomial-basis confluent Vandermonde coefficient vector `V.pinv *ᵥ rhs`. -/
noncomputable def polyfitConfluentCoeff {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ)
    (rhs : Fin (ℓ + 1) × Fin m → 𝕜) : Fin (n + 1) → 𝕜 :=
  (confluentVandermonde x n ℓ).pinv *ᵥ rhs

/-- Definitional expansion of `polyfitConfluentCoeff`. -/
theorem polyfitConfluentCoeff_def {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ)
    (rhs : Fin (ℓ + 1) × Fin m → 𝕜) :
    polyfitConfluentCoeff x n ℓ rhs = (confluentVandermonde x n ℓ).pinv *ᵥ rhs := by rfl

/-- Entrywise evaluation of `polyfitConfluentCoeff`. -/
@[simp, grind =] theorem polyfitConfluentCoeff_apply {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ)
    (rhs : Fin (ℓ + 1) × Fin m → 𝕜) (k : Fin (n + 1)) :
    polyfitConfluentCoeff x n ℓ rhs k = ((confluentVandermonde x n ℓ).pinv *ᵥ rhs) k := by rfl

/-- Arnoldi-basis coefficient vector using basis order `ℓ_basis` and fitting order `ℓ_fit`. -/
noncomputable def polyfitArnoldiCoeff {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis ℓ_fit : ℕ)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) : Fin (n + 1) → 𝕜 :=
  (confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x ℓ_fit).pinv *ᵥ rhs

/-- Definitional expansion of `polyfitArnoldiCoeff`. -/
theorem polyfitArnoldiCoeff_def {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis ℓ_fit : ℕ)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) : polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs =
      (confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x ℓ_fit).pinv *ᵥ rhs := by rfl

/-- Entrywise evaluation of `polyfitArnoldiCoeff`. -/
@[simp, grind =] theorem polyfitArnoldiCoeff_apply {m : ℕ} (x : Fin m → 𝕜) (n ℓ_basis ℓ_fit : ℕ)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) (k : Fin (n + 1)) :
    polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs k =
      ((confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x ℓ_fit).pinv *ᵥ rhs) k := by rfl

/-- Any linear combination of the first `n + 1` Arnoldi basis polynomials lies in `degreeLE K n`.
-/
theorem mem_degreeLE_sum_C_mul_arnoldiBasisPoly {K : Type*} [Field K] {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (d : Fin (n + 1) → K) :
    (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k) ∈
      Polynomial.degreeLE K n :=
  Submodule.sum_mem _ fun k _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ (d k) (arnoldiBasisPoly_mem_degreeLE H k)

/-- Monomial conversion identity for Arnoldi linear combinations. -/
theorem sum_C_mul_arnoldiBasisPoly_eq_polyCoeffEquiv {K : Type*} [Field K] {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (d : Fin (n + 1) → K) :
    (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k) =
      (polyCoeffEquiv K n (arnoldiToMonomialMatrix H *ᵥ d) : K[X]) := by
  have hmem1 := mem_degreeLE_sum_C_mul_arnoldiBasisPoly H d
  have hmem2 := (polyCoeffEquiv K n (arnoldiToMonomialMatrix H *ᵥ d)).2
  ext j; by_cases hj : j ≤ n
  · let j' : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have h1 : (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k).coeff j =
        (arnoldiToMonomialMatrix H *ᵥ d) j' := by
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, arnoldiToMonomialMatrix_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have h2 : (polyCoeffEquiv K n (arnoldiToMonomialMatrix H *ᵥ d) : K[X]).coeff j =
        (arnoldiToMonomialMatrix H *ᵥ d) j' := by
      simpa only [polyCoeffVec_apply] using
        congr_fun (polyCoeffVec_polyCoeffEquiv (R := K) (arnoldiToMonomialMatrix H *ᵥ d)) j'
    rw [h1, h2]
  · have hlt (p : K[X]) (hp : p ∈ Polynomial.degreeLE K n) : p.natDegree < j :=
      lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hp))
        (Nat.lt_of_not_ge hj)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlt _ hmem1),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlt _ hmem2)]

/-- Under non-breakdown, `Matrix.arnoldiQ` has unitary columns. -/
theorem isUnitaryCols_arnoldiQ_confluentKrylovOp {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    (Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)).IsUnitaryCols :=
  Matrix.isUnitaryCols_iff.mpr (Matrix.conjTranspose_arnoldiQ_mul_self hdim)

private lemma confluentArnoldiQ_eq_arnoldiQ_mul_smul_one {m n ℓ : ℕ} (x : Fin m → 𝕜) :
    confluentArnoldiQ x n ℓ =
      Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1) *
        ((Real.sqrt m : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) := by
  rw [confluentArnoldiQ_def, Matrix.mul_smul, Matrix.mul_one]

private lemma isUnit_smul_one_fin {R : Type*} [Field R] {r : ℕ} {c : R} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact (pow_ne_zero (r + 1) hc).isUnit

private lemma inv_smul_one_fin {R : Type*} [Field R] {r : ℕ} {c : R} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R))⁻¹ = c⁻¹ • 1 :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

/-- Under non-breakdown, `(confluentArnoldiQ x n ℓ).pinv = (m : 𝕜)⁻¹ • Qᴴ`. -/
theorem pinv_confluentArnoldiQ {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    (confluentArnoldiQ x n ℓ).pinv = (m : 𝕜)⁻¹ • (confluentArnoldiQ x n ℓ)ᴴ := by
  have hm : 1 ≤ m := one_le_of_finrank_krylovSubspace_confluentInitEucl hdim
  have hc : (Real.sqrt m : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  conv_lhs => rw [confluentArnoldiQ_eq_arnoldiQ_mul_smul_one x,
    (isUnitaryCols_arnoldiQ_confluentKrylovOp hdim).pinv_mul_of_isUnit (isUnit_smul_one_fin hc),
    inv_smul_one_fin hc, Matrix.smul_mul, Matrix.one_mul]
  rw [confluentArnoldiQ_def, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    smul_smul]; congr 1
  have hsq : (Real.sqrt m : 𝕜) * (Real.sqrt m : 𝕜) = (m : 𝕜) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)
  field_simp [hc]; simpa [sq] using hsq.symm

section L2NormQ
open scoped Matrix.Norms.L2Operator

/-- Under non-breakdown, `‖confluentArnoldiQ x n ℓ‖ = √m` in the Euclidean spectral norm. -/
theorem l2_opNorm_confluentArnoldiQ {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    ‖confluentArnoldiQ x n ℓ‖ = Real.sqrt m := by
  rw [confluentArnoldiQ_eq_arnoldiQ_mul_smul_one x,
    (isUnitaryCols_arnoldiQ_confluentKrylovOp hdim).l2_opNorm_mul, norm_smul,
    ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp [abs_of_nonneg (Real.sqrt_nonneg m)]

/-- Under non-breakdown, `‖(confluentArnoldiQ x n ℓ).pinv‖ = (√m)⁻¹` in the spectral norm. -/
theorem l2_opNorm_pinv_confluentArnoldiQ {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    ‖(confluentArnoldiQ x n ℓ).pinv‖ = (Real.sqrt m)⁻¹ := by
  have hm : 1 ≤ m := one_le_of_finrank_krylovSubspace_confluentInitEucl hdim
  have hsqrt_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hc : (Real.sqrt m : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hsqrt_pos.ne'
  rw [confluentArnoldiQ_eq_arnoldiQ_mul_smul_one x,
    (isUnitaryCols_arnoldiQ_confluentKrylovOp hdim).l2_opNorm_pinv_mul_of_isUnit
      (isUnit_smul_one_fin hc), inv_smul_one_fin hc, norm_smul, ← Matrix.diagonal_one,
    Matrix.l2_opNorm_diagonal]
  simp [hsqrt_pos.le]

end L2NormQ

/-- Under non-breakdown, `(confluentArnoldiQ x n ℓ).pinvCondNumber = 1`. -/
theorem pinvCondNumber_confluentArnoldiQ {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    (confluentArnoldiQ x n ℓ).pinvCondNumber = 1 := by
  have hm : 1 ≤ m := one_le_of_finrank_krylovSubspace_confluentInitEucl hdim
  have hc : (Real.sqrt m : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  rw [confluentArnoldiQ_eq_arnoldiQ_mul_smul_one x,
    (isUnitaryCols_arnoldiQ_confluentKrylovOp hdim).pinvCondNumber_mul_of_isUnit
      (isUnit_smul_one_fin hc), Matrix.l2CondNumber_smul_of_ne_zero _ hc, Matrix.l2CondNumber_one]

/-- Under non-breakdown, `polyfitArnoldiCoeff x n ℓ ℓ rhs = (confluentArnoldiQ x n ℓ).pinv *ᵥ rhs`.
-/
theorem polyfitArnoldiCoeff_self_eq_pinv_confluentArnoldiQ {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) (rhs : Fin (ℓ + 1) × Fin m → 𝕜) :
    polyfitArnoldiCoeff x n ℓ ℓ rhs = (confluentArnoldiQ x n ℓ).pinv *ᵥ rhs := by
  rw [polyfitArnoldiCoeff_def, confluentArnoldiQ_eq_confluentEvalMatrix hdim]

/-- Under non-breakdown, `polyfitArnoldiCoeff x n ℓ ℓ rhs = (m : 𝕜)⁻¹ • (Qᴴ *ᵥ rhs)`. -/
theorem polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) (rhs : Fin (ℓ + 1) × Fin m → 𝕜) :
    polyfitArnoldiCoeff x n ℓ ℓ rhs = ((m : 𝕜)⁻¹) • ((confluentArnoldiQ x n ℓ)ᴴ *ᵥ rhs) := by
  rw [polyfitArnoldiCoeff_self_eq_pinv_confluentArnoldiQ hdim rhs, pinv_confluentArnoldiQ hdim,
    Matrix.smul_mulVec]

/-- Cardinality-criterion specialization of `pinvCondNumber_confluentArnoldiQ`. -/
theorem pinvCondNumber_confluentArnoldiQ_of_card [DecidableEq 𝕜] {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (ℓ + 1) * (Finset.univ.image x).card) :
    (confluentArnoldiQ x n ℓ).pinvCondNumber = 1 :=
  pinvCondNumber_confluentArnoldiQ (finrank_krylovSubspace_confluentInitEucl hcard)

/-- Cardinality-criterion specialization of `polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec`. -/
theorem polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec_of_card [DecidableEq 𝕜] {m n ℓ : ℕ}
    {x : Fin m → 𝕜} (hcard : n + 1 ≤ (ℓ + 1) * (Finset.univ.image x).card)
    (rhs : Fin (ℓ + 1) × Fin m → 𝕜) :
    polyfitArnoldiCoeff x n ℓ ℓ rhs = ((m : 𝕜)⁻¹) • ((confluentArnoldiQ x n ℓ)ᴴ *ᵥ rhs) :=
  polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec
    (finrank_krylovSubspace_confluentInitEucl hcard) rhs

/-- Full column rank inheritance from `confluentVandermonde` to `confluentEvalMatrix`. -/
theorem mulVec_confluentEvalMatrix_injective {m n ℓ_fit : ℕ} {x : Fin m → 𝕜}
    {H : Matrix (Fin (n + 1)) (Fin n) 𝕜} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hinj : Function.Injective (confluentVandermonde x n ℓ_fit).mulVec) :
    Function.Injective (confluentEvalMatrix H x ℓ_fit).mulVec := by
  intro u v huv
  rw [confluentEvalMatrix_eq_confluentVandermonde_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at huv
  have hmul := congr_arg (monomialToArnoldiMatrix H).mulVec (hinj huv)
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    monomialToArnoldiMatrix_mul_arnoldiToMonomialMatrix hH, Matrix.one_mulVec,
    Matrix.one_mulVec] at hmul

/-- Exact pseudoinverse change-of-basis identity under full column rank. -/
theorem pinv_confluentVandermonde_eq_arnoldiToMonomialMatrix_mul_pinv {m n ℓ_fit : ℕ}
    {x : Fin m → 𝕜} {H : Matrix (Fin (n + 1)) (Fin n) 𝕜} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hinj : Function.Injective (confluentVandermonde x n ℓ_fit).mulVec) :
    (confluentVandermonde x n ℓ_fit).pinv =
      arnoldiToMonomialMatrix H * (confluentEvalMatrix H x ℓ_fit).pinv := by
  set V := confluentVandermonde x n ℓ_fit; set W := confluentEvalMatrix H x ℓ_fit
  set R := arnoldiToMonomialMatrix H; set Rinv := monomialToArnoldiMatrix H
  have hW_eq : W = V * R := confluentEvalMatrix_eq_confluentVandermonde_mul H x ℓ_fit
  have hV_eq : V = W * Rinv := confluentVandermonde_eq_confluentEvalMatrix_mul hH x ℓ_fit
  have hgram : IsUnit (Vᴴ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hinj)
  have hnormal : (Vᴴ * V) * (R * W.pinv) = Vᴴ := calc
    (Vᴴ * V) * (R * W.pinv) = (Vᴴ * (V * R)) * W.pinv := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ V R]
    _ = ((W * Rinv)ᴴ * W) * W.pinv := by rw [← hW_eq, hV_eq]
    _ = Rinvᴴ * (Wᴴ * W * W.pinv) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Rinvᴴ, Matrix.mul_assoc Rinvᴴ]
    _ = Vᴴ := by rw [Matrix.conjTranspose_mul_self_mul_pinv, ← Matrix.conjTranspose_mul, ← hV_eq]
  calc V.pinv = ((Vᴴ * V)⁻¹ * (Vᴴ * V)) * V.pinv := by
        rw [Matrix.nonsing_inv_mul _ hgram, Matrix.one_mul]
       _ = (Vᴴ * V)⁻¹ * ((Vᴴ * V) * (R * W.pinv)) := by
        rw [Matrix.mul_assoc, Matrix.conjTranspose_mul_self_mul_pinv, hnormal]
       _ = R * W.pinv := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hgram, Matrix.one_mul]

/-- Monomial-coordinate recovery from any unreduced Arnoldi Hessenberg matrix `H`. -/
theorem polyfitConfluentCoeff_eq_arnoldiToMonomialMatrix_mulVec {m n ℓ_fit : ℕ} {x : Fin m → 𝕜}
    {H : Matrix (Fin (n + 1)) (Fin n) 𝕜} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hinj : Function.Injective (confluentVandermonde x n ℓ_fit).mulVec)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) : polyfitConfluentCoeff x n ℓ_fit rhs =
      arnoldiToMonomialMatrix H *ᵥ ((confluentEvalMatrix H x ℓ_fit).pinv *ᵥ rhs) := by
  rw [polyfitConfluentCoeff_def,
    pinv_confluentVandermonde_eq_arnoldiToMonomialMatrix_mul_pinv hH hinj, Matrix.mulVec_mulVec]

/-- Exact evaluation equivalence on any grid `s : Fin M → 𝕜` and derivative order `ℓ_eval`. -/
theorem confluentEvalMatrix_mulVec_pinv_eq_confluentVandermonde {m M n ℓ_fit ℓ_eval : ℕ}
    {x : Fin m → 𝕜} {H : Matrix (Fin (n + 1)) (Fin n) 𝕜} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hinj : Function.Injective (confluentVandermonde x n ℓ_fit).mulVec)
    (s : Fin M → 𝕜) (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) :
    confluentEvalMatrix H s ℓ_eval *ᵥ ((confluentEvalMatrix H x ℓ_fit).pinv *ᵥ rhs) =
      confluentVandermonde s n ℓ_eval *ᵥ polyfitConfluentCoeff x n ℓ_fit rhs := by
  rw [confluentEvalMatrix_eq_confluentVandermonde_mul, ← Matrix.mulVec_mulVec,
    ← polyfitConfluentCoeff_eq_arnoldiToMonomialMatrix_mulVec hH hinj]

/-- Exact polynomial identity in `𝕜[X]` between Arnoldi and confluent Vandermonde fits. -/
theorem sum_C_mul_arnoldiBasisPoly_pinv_eq {m n ℓ_fit : ℕ} {x : Fin m → 𝕜}
    {H : Matrix (Fin (n + 1)) (Fin n) 𝕜} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hinj : Function.Injective (confluentVandermonde x n ℓ_fit).mulVec)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) :
    (∑ k : Fin (n + 1),
        Polynomial.C (((confluentEvalMatrix H x ℓ_fit).pinv *ᵥ rhs) k) * arnoldiBasisPoly H k) =
      (polyCoeffEquiv 𝕜 n (polyfitConfluentCoeff x n ℓ_fit rhs) : 𝕜[X]) := by
  rw [sum_C_mul_arnoldiBasisPoly_eq_polyCoeffEquiv,
    ← polyfitConfluentCoeff_eq_arnoldiToMonomialMatrix_mulVec hH hinj]

/-- Cardinality-criterion monomial-coordinate recovery for `polyfitArnoldiCoeff`. -/
theorem polyfitConfluentCoeff_eq_arnoldiToMonomialMatrix_mulVec_polyfitArnoldiCoeff [DecidableEq 𝕜]
    {m n ℓ_basis ℓ_fit : ℕ} {x : Fin m → 𝕜}
    (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_fit : n + 1 ≤ (ℓ_fit + 1) * (Finset.univ.image x).card)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) : polyfitConfluentCoeff x n ℓ_fit rhs =
      arnoldiToMonomialMatrix (confluentArnoldiH x n ℓ_basis) *ᵥ
        polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs :=
  polyfitConfluentCoeff_eq_arnoldiToMonomialMatrix_mulVec (confluentArnoldiH_succ_ne_zero
    (finrank_krylovSubspace_confluentInitEucl hcard_basis))
    (mulVec_confluentVandermonde_injective hcard_fit) rhs

/-- Cardinality-criterion evaluation equivalence for `polyfitArnoldiCoeff`. -/
theorem confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq [DecidableEq 𝕜]
    {m M n ℓ_basis ℓ_fit ℓ_eval : ℕ} {x : Fin m → 𝕜}
    (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_fit : n + 1 ≤ (ℓ_fit + 1) * (Finset.univ.image x).card) (s : Fin M → 𝕜)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) : confluentEvalMatrix (confluentArnoldiH x n ℓ_basis)
      s ℓ_eval *ᵥ polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs =
      confluentVandermonde s n ℓ_eval *ᵥ polyfitConfluentCoeff x n ℓ_fit rhs :=
  confluentEvalMatrix_mulVec_pinv_eq_confluentVandermonde (confluentArnoldiH_succ_ne_zero
    (finrank_krylovSubspace_confluentInitEucl hcard_basis))
    (mulVec_confluentVandermonde_injective hcard_fit) s rhs

/-- Cardinality-criterion polynomial identity in `𝕜[X]` for `polyfitArnoldiCoeff`. -/
theorem sum_C_mul_arnoldiBasisPoly_polyfitArnoldiCoeff_eq [DecidableEq 𝕜]
    {m n ℓ_basis ℓ_fit : ℕ} {x : Fin m → 𝕜}
    (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_fit : n + 1 ≤ (ℓ_fit + 1) * (Finset.univ.image x).card)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) :
    (∑ k : Fin (n + 1), Polynomial.C (polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs k) *
        arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k) =
      (polyCoeffEquiv 𝕜 n (polyfitConfluentCoeff x n ℓ_fit rhs) : 𝕜[X]) :=
  sum_C_mul_arnoldiBasisPoly_pinv_eq (confluentArnoldiH_succ_ne_zero
    (finrank_krylovSubspace_confluentInitEucl hcard_basis))
    (mulVec_confluentVandermonde_injective hcard_fit) rhs

/-- **Regime 1 (`polyfitAh` + `polyvalAh`)**: `(1, 1, 1)` matches `polyfith` + `polyvalh`. -/
theorem regime1_polyfitAh_polyvalAh_eq [DecidableEq 𝕜] {m M n : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ 2 * (Finset.univ.image x).card) (s : Fin M → 𝕜) (rhs : Fin 2 × Fin m → 𝕜) :
    (confluentArnoldiQ x n 1).pinvCondNumber = 1 ∧
      polyfitArnoldiCoeff x n 1 1 rhs = ((m : 𝕜)⁻¹) • ((confluentArnoldiQ x n 1)ᴴ *ᵥ rhs) ∧
      confluentEvalMatrix (confluentArnoldiH x n 1) s 1 *ᵥ polyfitArnoldiCoeff x n 1 1 rhs =
        confluentVandermonde s n 1 *ᵥ polyfitConfluentCoeff x n 1 rhs := by
  have hcard' : n + 1 ≤ (1 + 1) * (Finset.univ.image x).card := by simpa only [one_add_one_eq_two]
  exact ⟨pinvCondNumber_confluentArnoldiQ_of_card hcard',
    polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec_of_card hcard' rhs,
    confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq hcard' hcard' s rhs⟩

/-- **Regime 2 (`polyfitA` + `polyvalAh`)**: `(0, 0, 1)` matches `polyfit` + `polyvalh`. -/
theorem regime2_polyfitA_polyvalAh_eq [DecidableEq 𝕜] {m M n : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (Finset.univ.image x).card) (s : Fin M → 𝕜) (rhs : Fin 1 × Fin m → 𝕜) :
    (confluentArnoldiQ x n 0).pinvCondNumber = 1 ∧
      polyfitArnoldiCoeff x n 0 0 rhs = ((m : 𝕜)⁻¹) • ((confluentArnoldiQ x n 0)ᴴ *ᵥ rhs) ∧
      confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ polyfitArnoldiCoeff x n 0 0 rhs =
        confluentVandermonde s n 1 *ᵥ polyfitConfluentCoeff x n 0 rhs := by
  have hcard' : n + 1 ≤ (0 + 1) * (Finset.univ.image x).card := by simpa only [zero_add, one_mul]
  exact ⟨pinvCondNumber_confluentArnoldiQ_of_card hcard',
    polyfitArnoldiCoeff_self_eq_conjTranspose_mulVec_of_card hcard' rhs,
    confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq hcard' hcard' s rhs⟩

/-- **Regime 3**: `(1, 0, 1)` matches Regime 2 and naive `polyfit` + `polyvalh`. -/
theorem regime3_hermiteBasis_valueFit_hermiteEval_eq [DecidableEq 𝕜] {m M n : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (Finset.univ.image x).card) (s : Fin M → 𝕜) (rhs : Fin 1 × Fin m → 𝕜) :
    confluentEvalMatrix (confluentArnoldiH x n 1) s 1 *ᵥ polyfitArnoldiCoeff x n 1 0 rhs =
      confluentVandermonde s n 1 *ᵥ polyfitConfluentCoeff x n 0 rhs ∧
      confluentEvalMatrix (confluentArnoldiH x n 1) s 1 *ᵥ polyfitArnoldiCoeff x n 1 0 rhs =
        confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ polyfitArnoldiCoeff x n 0 0 rhs := by
  have h0 : n + 1 ≤ (0 + 1) * (Finset.univ.image x).card := by simpa only [zero_add, one_mul]
  have heq3 := confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq (ℓ_basis := 1) (ℓ_fit := 0)
    (ℓ_eval := 1) (by omega) h0 s rhs
  exact ⟨heq3, heq3.trans (confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq (ℓ_basis := 0)
    (ℓ_fit := 0) (ℓ_eval := 1) h0 h0 s rhs).symm⟩

/-- **Regime 4**: `(0, 1, 1)` matches Regime 1 and naive `polyfith` + `polyvalh`. -/
theorem regime4_valueBasis_hermiteFit_hermiteEval_eq [DecidableEq 𝕜] {m M n : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (Finset.univ.image x).card) (s : Fin M → 𝕜) (rhs : Fin 2 × Fin m → 𝕜) :
    confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ polyfitArnoldiCoeff x n 0 1 rhs =
      confluentVandermonde s n 1 *ᵥ polyfitConfluentCoeff x n 1 rhs ∧
      confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ polyfitArnoldiCoeff x n 0 1 rhs =
        confluentEvalMatrix (confluentArnoldiH x n 1) s 1 *ᵥ polyfitArnoldiCoeff x n 1 1 rhs := by
  have h0 : n + 1 ≤ (0 + 1) * (Finset.univ.image x).card := by simpa only [zero_add, one_mul]
  have h1 : n + 1 ≤ (1 + 1) * (Finset.univ.image x).card := by omega
  have heq4 := confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq (ℓ_basis := 0) (ℓ_fit := 1)
    (ℓ_eval := 1) h0 h1 s rhs
  exact ⟨heq4, heq4.trans (confluentEvalMatrix_mulVec_polyfitArnoldiCoeff_eq (ℓ_basis := 1)
    (ℓ_fit := 1) (ℓ_eval := 1) h1 h1 s rhs).symm⟩

/-- Regimes 1 and 4 produce the exact same fitted polynomial in `𝕜[X]` and identical evaluations. -/
theorem regime1_eq_regime4_poly_and_eval [DecidableEq 𝕜] {m M n : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (Finset.univ.image x).card) (s : Fin M → 𝕜) (rhs : Fin 2 × Fin m → 𝕜) :
    (∑ k : Fin (n + 1),
        Polynomial.C (polyfitArnoldiCoeff x n 1 1 rhs k) *
          arnoldiBasisPoly (confluentArnoldiH x n 1) k) =
      (∑ k : Fin (n + 1),
        Polynomial.C (polyfitArnoldiCoeff x n 0 1 rhs k) *
          arnoldiBasisPoly (confluentArnoldiH x n 0) k) ∧
      confluentEvalMatrix (confluentArnoldiH x n 1) s 1 *ᵥ polyfitArnoldiCoeff x n 1 1 rhs =
        confluentEvalMatrix (confluentArnoldiH x n 0) s 1 *ᵥ polyfitArnoldiCoeff x n 0 1 rhs := by
  have h0 : n + 1 ≤ (0 + 1) * (Finset.univ.image x).card := by simpa only [zero_add, one_mul]
  have h1 : n + 1 ≤ (1 + 1) * (Finset.univ.image x).card := by omega
  exact ⟨(sum_C_mul_arnoldiBasisPoly_polyfitArnoldiCoeff_eq h1 h1 rhs).trans
      (sum_C_mul_arnoldiBasisPoly_polyfitArnoldiCoeff_eq h0 h1 rhs).symm,
    (regime4_valueBasis_hermiteFit_hermiteEval_eq hcard s rhs).2.symm⟩

/-- `polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs` solves `Matrix.IsLeastSquaresSol`. -/
theorem isLeastSquaresSol_polyfitArnoldiCoeff {m n ℓ_basis ℓ_fit : ℕ} (x : Fin m → 𝕜)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) :
    Matrix.IsLeastSquaresSol (confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x ℓ_fit)
      (WithLp.toLp 2 rhs) (WithLp.toLp 2 (polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs)) := by
  have hsol : (confluentEvalMatrix (confluentArnoldiH x n ℓ_basis) x ℓ_fit).pinv.toEuclideanLin
      (WithLp.toLp 2 rhs) = WithLp.toLp 2 (polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, polyfitArnoldiCoeff_def]
  rw [← hsol]; exact Matrix.isLeastSquaresSol_pinv _ (WithLp.toLp 2 rhs)

/-- Squared Euclidean residual norm identity `‖M c - rhs‖₂² = ∑ p, ‖(M *ᵥ c) p - rhs p‖²`. -/
theorem norm_sq_toEuclideanLin_sub_toLp {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (M : Matrix I J 𝕜) (rhs : I → 𝕜) (c : J → 𝕜) :
    ‖M.toEuclideanLin (WithLp.toLp 2 c) - WithLp.toLp 2 rhs‖ ^ 2 =
      ∑ p : I, ‖(M *ᵥ c) p - rhs p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Variational equivalence between `Matrix.IsLeastSquaresSol` and Hermite residual sums. -/
theorem isLeastSquaresSol_confluentEvalMatrix_iff_sum_sq {m n ℓ_fit : ℕ} {x : Fin m → 𝕜}
    {H : Matrix (Fin (n + 1)) (Fin n) 𝕜} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) (d : Fin (n + 1) → 𝕜) :
    Matrix.IsLeastSquaresSol (confluentEvalMatrix H x ℓ_fit) (WithLp.toLp 2 rhs)
        (WithLp.toLp 2 d) ↔
      ∀ P ∈ Polynomial.degreeLE 𝕜 n,
        ∑ p : Fin (ℓ_fit + 1) × Fin m,
          ‖(Polynomial.derivative^[(p.1 : ℕ)]
            (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k)).eval (x p.2) -
            rhs p‖ ^ 2 ≤
          ∑ p : Fin (ℓ_fit + 1) × Fin m,
            ‖(Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) - rhs p‖ ^ 2 := by
  let W := confluentEvalMatrix H x ℓ_fit
  have hWd (p : Fin (ℓ_fit + 1) × Fin m) : (W *ᵥ d) p = (Polynomial.derivative^[(p.1 : ℕ)]
      (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k)).eval (x p.2) :=
    confluentEvalMatrix_mulVec_apply H x ℓ_fit d p.1 p.2
  have hW_eval (P : 𝕜[X]) (hP : P ∈ Polynomial.degreeLE 𝕜 n) (p : Fin (ℓ_fit + 1) × Fin m) :
      (W *ᵥ (monomialToArnoldiMatrix H *ᵥ polyCoeffVec n P)) p =
        (Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) := by
    rw [Matrix.mulVec_mulVec, ← confluentVandermonde_eq_confluentEvalMatrix_mul hH x ℓ_fit,
      confluentVandermonde_mulVec_polyCoeffVec x ℓ_fit hP, confluentEvalVec_apply]
  rw [Matrix.isLeastSquaresSol_iff]; constructor
  · intro hmin P hP
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (hmin (WithLp.toLp 2 (monomialToArnoldiMatrix H *ᵥ polyCoeffVec n P))) 2
    rw [norm_sq_toEuclideanLin_sub_toLp, norm_sq_toEuclideanLin_sub_toLp] at hsq
    exact hsq.trans_eq (Finset.sum_congr rfl fun p _ ↦ by rw [hW_eval P hP p])
      |>.trans_eq' (Finset.sum_congr rfl fun p _ ↦ by rw [hWd p])
  · intro hmin y; let c := y.ofLp
    have hy : y = WithLp.toLp 2 c := by apply WithLp.ofLp_injective 2; rfl
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hy, norm_sq_toEuclideanLin_sub_toLp, norm_sq_toEuclideanLin_sub_toLp]
    exact (hmin _ (mem_degreeLE_sum_C_mul_arnoldiBasisPoly H c)).trans_eq
      (Finset.sum_congr rfl fun p _ ↦ by
        rw [confluentEvalMatrix_mulVec_apply H x ℓ_fit c p.1 p.2])
      |>.trans_eq' (Finset.sum_congr rfl fun p _ ↦ by rw [hWd p])

/-- Variational polynomial minimization theorem for `polyfitArnoldiCoeff`. -/
theorem polyfitArnoldiCoeff_minimizes_hermite_residual [DecidableEq 𝕜] {m n ℓ_basis ℓ_fit : ℕ}
    {x : Fin m → 𝕜} (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) :
    let P_sol : 𝕜[X] := ∑ k : Fin (n + 1),
      Polynomial.C (polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs k) *
        arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
    P_sol ∈ Polynomial.degreeLE 𝕜 n ∧
      ∀ P ∈ Polynomial.degreeLE 𝕜 n,
        ∑ p : Fin (ℓ_fit + 1) × Fin m,
          ‖(Polynomial.derivative^[(p.1 : ℕ)] P_sol).eval (x p.2) - rhs p‖ ^ 2 ≤
          ∑ p : Fin (ℓ_fit + 1) × Fin m,
            ‖(Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) - rhs p‖ ^ 2 :=
  ⟨mem_degreeLE_sum_C_mul_arnoldiBasisPoly _ _,
    (isLeastSquaresSol_confluentEvalMatrix_iff_sum_sq
      (confluentArnoldiH_succ_ne_zero (finrank_krylovSubspace_confluentInitEucl hcard_basis))
      rhs (polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs)).mp
      (isLeastSquaresSol_polyfitArnoldiCoeff x rhs)⟩

/-- Unique variational polynomial characterization of `polyfitArnoldiCoeff` under full rank. -/
theorem existsUnique_min_hermite_residual_polyfitArnoldi [DecidableEq 𝕜] {m n ℓ_basis ℓ_fit : ℕ}
    {x : Fin m → 𝕜} (hcard_basis : n + 1 ≤ (ℓ_basis + 1) * (Finset.univ.image x).card)
    (hcard_fit : n + 1 ≤ (ℓ_fit + 1) * (Finset.univ.image x).card)
    (rhs : Fin (ℓ_fit + 1) × Fin m → 𝕜) :
    let P_sol : 𝕜[X] := ∑ k : Fin (n + 1),
      Polynomial.C (polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs k) *
        arnoldiBasisPoly (confluentArnoldiH x n ℓ_basis) k
    (∃! P : 𝕜[X], P ∈ Polynomial.degreeLE 𝕜 n ∧
      ∀ Q ∈ Polynomial.degreeLE 𝕜 n,
        ∑ p : Fin (ℓ_fit + 1) × Fin m,
          ‖(Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) - rhs p‖ ^ 2 ≤
          ∑ p : Fin (ℓ_fit + 1) × Fin m,
            ‖(Polynomial.derivative^[(p.1 : ℕ)] Q).eval (x p.2) - rhs p‖ ^ 2) ∧
    (∀ P ∈ Polynomial.degreeLE 𝕜 n,
      (∀ Q ∈ Polynomial.degreeLE 𝕜 n,
        ∑ p : Fin (ℓ_fit + 1) × Fin m,
          ‖(Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) - rhs p‖ ^ 2 ≤
          ∑ p : Fin (ℓ_fit + 1) × Fin m,
            ‖(Polynomial.derivative^[(p.1 : ℕ)] Q).eval (x p.2) - rhs p‖ ^ 2) → P = P_sol) := by
  dsimp only
  let H := confluentArnoldiH x n ℓ_basis
  let d := polyfitArnoldiCoeff x n ℓ_basis ℓ_fit rhs
  let P_sol : 𝕜[X] := ∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k
  have hH := confluentArnoldiH_succ_ne_zero (finrank_krylovSubspace_confluentInitEucl hcard_basis)
  have hinj_W := mulVec_confluentEvalMatrix_injective hH
    (mulVec_confluentVandermonde_injective hcard_fit)
  obtain ⟨hP_mem, hP_min⟩ := polyfitArnoldiCoeff_minimizes_hermite_residual hcard_basis rhs
  have huniq : ∀ P ∈ Polynomial.degreeLE 𝕜 n, (∀ Q ∈ Polynomial.degreeLE 𝕜 n,
      ∑ p : Fin (ℓ_fit + 1) × Fin m,
        ‖(Polynomial.derivative^[(p.1 : ℕ)] P).eval (x p.2) - rhs p‖ ^ 2 ≤
        ∑ p : Fin (ℓ_fit + 1) × Fin m,
          ‖(Polynomial.derivative^[(p.1 : ℕ)] Q).eval (x p.2) - rhs p‖ ^ 2) → P = P_sol := by
    intro P hP hminP; let c := monomialToArnoldiMatrix H *ᵥ polyCoeffVec n P
    have hP_eq : P = ∑ k : Fin (n + 1), Polynomial.C (c k) * arnoldiBasisPoly H k := by
      rw [sum_C_mul_arnoldiBasisPoly_eq_polyCoeffEquiv, Matrix.mulVec_mulVec,
        arnoldiToMonomialMatrix_mul_monomialToArnoldiMatrix hH, Matrix.one_mulVec]
      simpa only [polyCoeffEquiv_symm_apply] using
        congr_arg Subtype.val ((polyCoeffEquiv 𝕜 n).apply_symm_apply ⟨P, hP⟩).symm
    have hmin_c : ∀ Q ∈ Polynomial.degreeLE 𝕜 n, ∑ p : Fin (ℓ_fit + 1) × Fin m,
        ‖(Polynomial.derivative^[(p.1 : ℕ)]
          (∑ k : Fin (n + 1), Polynomial.C (c k) * arnoldiBasisPoly H k)).eval (x p.2) -
          rhs p‖ ^ 2 ≤
        ∑ p : Fin (ℓ_fit + 1) × Fin m,
          ‖(Polynomial.derivative^[(p.1 : ℕ)] Q).eval (x p.2) - rhs p‖ ^ 2 := by
      simpa only [← hP_eq] using hminP
    have hlin := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      ((isLeastSquaresSol_confluentEvalMatrix_iff_sum_sq (x := x) hH rhs c).mpr hmin_c)).trans
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (isLeastSquaresSol_polyfitArnoldiCoeff x rhs)).symm
    have hcd : c = d := hinj_W <| by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
        congr_arg (WithLp.ofLp (p := 2)) hlin
    rw [hP_eq, hcd]
  exact ⟨⟨P_sol, ⟨hP_mem, hP_min⟩, fun P ⟨hP, hminP⟩ ↦ huniq P hP hminP⟩, huniq⟩

end LeastSquaresRegimes

end Papers.arxiv_2207_01852
