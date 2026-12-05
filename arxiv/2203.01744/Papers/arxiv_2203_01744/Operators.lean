module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.TechnicalLemmas
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Linear Matrix Operators, Spectral Bounds, and Nesterov Potentials for AcSGD

Kronecker-product algebra, covariance spectral bounds, canonical block matrices, single-sample and
mini-batch linear matrix operators (`opT`, `opTil`, `opM` and adjoints), and Nesterov potential
bounds from Appendix A.3–A.4 and C.5 of Varre and Flammarion (arXiv:2203.01744v1).

## Main declarations

* `kron2_posSemidef`, `kron2_loewnerLE`, `frobInner_kron2`, `sum_kron2_pow`, `frobInner_sum_kron2`:
  Kronecker positivity, Loewner monotonicity, and spectral block-diagonal algebra.
* `trace_covMatrix_le_of_hasFourthMoment`, `loewnerLE_covMatrix_of_hasFourthMoment`,
  `one_le_kurtosis_of_hasUniformKurtosis`, `dim_le_statConditionNumber`: spectral bounds.
* `meanA`, `upsilonMat`, `xiMat`, `invAlpha2HInv`, `oneSubMeanAInv`: canonical block matrices.
* `opT`, `opTil`, `opM`, `opTAdj`, `opTilAdj`, `opMAdj`, `randJMinibatch`, `opTMinibatch`,
  `opMMinibatch`, `opMMinibatchAdj`: second-moment operators, Lemma 10, Remark 11, and mini-batch.
* `nesterovPotential_H`, `nesterovPotential_H_inverse`,
  `errata_nesterovPotential_H_inverse_counterexample`: Lemma 27, repaired Lemma 28 ($\le 2d$), and
  uniform one-hot counterexample to literal $\le 2$ (`asgd.tex:1021-1028`, `arXiv:2203.01744v1`, at
  $d=3, t=0$).
-/

public section
noncomputable section
namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Private Matrix, Block & Moment Helpers -/

private lemma fromBlocks_sub {m n : Type*} (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix m n ℝ)
    (C₁ C₂ : Matrix n m ℝ) (D₁ D₂ : Matrix n n ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by ext (i | i) (j | j) <;> rfl

private lemma matVec_sum_left {ι : Type*} (s : Finset ι) (M : ι → Mat d) (x : Vec d) :
    matVec (∑ i ∈ s, M i) x = ∑ i ∈ s, matVec (M i) x := by
  ext j; simp [matVec_apply, Matrix.sum_mulVec]

private lemma matVec_sum_right {ι : Type*} (s : Finset ι) (M : Mat d) (v : ι → Vec d) :
    matVec M (∑ i ∈ s, v i) = ∑ i ∈ s, matVec M (v i) := by
  induction s using Finset.cons_induction with
  | empty => simp | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, matVec_add, ih]

private lemma eq_of_matVec_eq {A B : Mat d} (h : ∀ v : Vec d, matVec A v = matVec B v) : A = B :=
  Matrix.ext fun i j ↦ by
    simpa [matVec_apply, Matrix.mulVec, dotProduct, PiLp.single_apply] using
      congr_arg (fun w : Vec d ↦ w i) (h (EuclideanSpace.single j 1))

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, f ω ∂μ
  have h2c : Integrable (fun ω ↦ 2 * c * f ω) μ := by simpa [mul_assoc] using hf.const_mul (2 * c)
  have hNn : 0 ≤ ∫ ω, (f ω ^ 2 - 2 * c * f ω + c ^ 2) ∂μ := integral_nonneg fun ω ↦ by
    change 0 ≤ f ω ^ 2 - 2 * c * f ω + c ^ 2; nlinarith [sq_nonneg (f ω - c)]
  have hA : ∫ ω, (f ω ^ 2 - 2 * c * f ω + c ^ 2) ∂μ =
      (∫ ω, (f ω ^ 2 - 2 * c * f ω) ∂μ) + ∫ _, c ^ 2 ∂μ :=
    integral_add (hf2.sub h2c) (integrable_const (c ^ 2))
  have hS : ∫ ω, (f ω ^ 2 - 2 * c * f ω) ∂μ = (∫ ω, f ω ^ 2 ∂μ) - ∫ ω, 2 * c * f ω ∂μ :=
    integral_sub hf2 h2c
  rw [hA, hS, integral_const_mul, integral_const] at hNn
  simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hNn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hNn; nlinarith

private lemma frobInner_conj_eq {n : Type*} [Fintype n] (A P B : Matrix n n ℝ) :
    frobInner A (P * B * Pᵀ) = frobInner (Pᵀ * A * P) B := by
  simp only [frobInner_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc Aᵀ (P * B) Pᵀ, Matrix.trace_mul_comm (Aᵀ * (P * B)) Pᵀ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ Aᵀ P]

private lemma fin2_posSemidef_of_nonneg {P : Matrix (Fin 2) (Fin 2) ℝ} (h10 : P 1 0 = P 0 1)
    (hnn : ∀ x : Fin 2 → ℝ,
      0 ≤ P 0 0 * x 0 ^ 2 + 2 * P 0 1 * (x 0 * x 1) + P 1 1 * x 1 ^ 2) : P.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [isHermitian_iff_isSymm, IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [h10])
    fun x ↦ by
      have h : star x ⬝ᵥ P *ᵥ x = P 0 0 * x 0 ^ 2 + 2 * P 0 1 * (x 0 * x 1) + P 1 1 * x 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial, h10]
        ring
      rw [h]; exact hnn x

private lemma expectMat_sum {n ι Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') (s : Finset ι)
    (F : ι → Ω' → Matrix n n ℝ) (hF : ∀ k ∈ s, MatIntegrable P (F k)) :
    expectMat P (fun ω ↦ ∑ k ∈ s, F k ω) = ∑ k ∈ s, expectMat P (F k) :=
  Matrix.ext fun i j ↦ by
    simpa only [expectMat_apply, Matrix.sum_apply] using integral_finsetSum s fun k hk ↦ hF k hk i j

/-! ### Kronecker Product Algebra, Spectral Basis & Loewner Order -/

@[simp] theorem kron2_zero_left (Q : Mat d) : kron2 (0 : Matrix (Fin 2) (Fin 2) ℝ) Q = 0 := by
  ext (i | i) (j | j) <;> simp [kron2_def]
@[simp] theorem kron2_zero_right (P : Matrix (Fin 2) (Fin 2) ℝ) : kron2 P (0 : Mat d) = 0 := by
  ext (i | i) (j | j) <;> simp [kron2_def]
@[simp] theorem kron2_neg_left (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    kron2 (-P) Q = -kron2 P Q := by ext (i | i) (j | j) <;> simp [kron2_def]
theorem kron2_add_right (P : Matrix (Fin 2) (Fin 2) ℝ) (Q₁ Q₂ : Mat d) :
    kron2 P (Q₁ + Q₂) = kron2 P Q₁ + kron2 P Q₂ := by
  ext (i | i) (j | j) <;> simp [kron2_def, smul_add]
theorem kron2_sub_left (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    kron2 (P₁ - P₂) Q = kron2 P₁ Q - kron2 P₂ Q := by
  rw [sub_eq_add_neg, kron2_add_left, kron2_neg_left, ← sub_eq_add_neg]
theorem kron2_sub_right (P : Matrix (Fin 2) (Fin 2) ℝ) (Q₁ Q₂ : Mat d) :
    kron2 P (Q₁ - Q₂) = kron2 P Q₁ - kron2 P Q₂ := by
  ext (i | i) (j | j) <;> simp [kron2_def, smul_sub]
theorem kron2_smul_right (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (Q : Mat d) :
    kron2 P (c • Q) = c • kron2 P Q := by ext (i | i) (j | j) <;> simp [kron2_def] <;> ring
theorem kron2_sum_left {ι : Type*} (s : Finset ι) (P : ι → Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    kron2 (∑ i ∈ s, P i) Q = ∑ i ∈ s, kron2 (P i) Q := by
  ext (j | j) (k | k) <;> simp [kron2_def, Matrix.sum_apply, Finset.sum_smul]
theorem kron2_sum_right {ι : Type*} (s : Finset ι) (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : ι → Mat d) :
    kron2 P (∑ i ∈ s, Q i) = ∑ i ∈ s, kron2 P (Q i) := by
  ext (j | j) (k | k) <;> simp [kron2_def, Matrix.sum_apply, Finset.smul_sum]
theorem frobInner_sum_left {n ι : Type*} [Fintype n] (s : Finset ι) (A : ι → Matrix n n ℝ)
    (B : Matrix n n ℝ) : frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  simp [frobInner_def, transpose_sum, Finset.sum_mul, trace_sum]
theorem frobInner_sum_right {n ι : Type*} [Fintype n] (s : Finset ι) (A : Matrix n n ℝ)
    (B : ι → Matrix n n ℝ) : frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  simp [frobInner_def, Finset.mul_sum, trace_sum]

/-- Outer-product law $(x \otimes y)(z \otimes w) = \langle y, z \rangle (x \otimes w)$. -/
theorem outer_mul_outer (x y z w : Vec d) : outer x y * outer z w = ⟪y, z⟫ • outer x w :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, outer_apply, inner_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [outer_apply, outer_apply]; ring

/-- Completeness relation $\sum_{i=1}^d e_i \otimes e_i = I$ for any orthonormal basis $(e_i)$. -/
theorem sum_outer_orthonormalBasis (e : OrthonormalBasis (Fin d) ℝ (Vec d)) :
    ∑ i : Fin d, outer (e i) (e i) = (1 : Mat d) := eq_of_matVec_eq fun x ↦ by
  rw [matVec_sum_left, matVec_one]; simp_rw [matVec_outer]; exact e.sum_repr' x

/-- Spectral decomposition $H = \sum_{i=1}^d \lambda_i (e_i \otimes e_i)$ for Hermitian $H$. -/
theorem isHermitian_eq_sum_outer {H : Mat d} (hH : H.IsHermitian) :
    H = ∑ i : Fin d, hH.eigenvalues i • outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) :=
  eq_of_matVec_eq fun v ↦ by
    have hEig : ∀ i : Fin d, matVec H (hH.eigenvectorBasis i) =
        hH.eigenvalues i • hH.eigenvectorBasis i := fun i ↦ by
      ext j; simpa [matVec_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j
    conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' v, matVec_sum_right]
    rw [matVec_sum_left]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [matVec_smul, hEig, matVec_smul_left, matVec_outer, smul_smul, smul_smul, mul_comm]

private lemma kron2_eq_sum_outer (P : Matrix (Fin 2) (Fin 2) ℝ) {H : Mat d} (hH : H.IsHermitian) :
    kron2 P H = ∑ i : Fin d, kron2 (hH.eigenvalues i • P)
      (outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i)) := by
  conv_lhs => rw [isHermitian_eq_sum_outer hH]
  rw [kron2_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [kron2_smul_right, ← kron2_smul_left]

private lemma dotProduct_kron2_outer_self (P : Matrix (Fin 2) (Fin 2) ℝ) (a : Vec d)
    (x : BlockVec d) :
    dotProduct x (kron2 P (outer a a) *ᵥ x) =
      dotProduct ![⟪WithLp.toLp 2 (x ∘ Sum.inl), a⟫, ⟪WithLp.toLp 2 (x ∘ Sum.inr), a⟫]
        (P *ᵥ ![⟪WithLp.toLp 2 (x ∘ Sum.inl), a⟫, ⟪WithLp.toLp 2 (x ∘ Sum.inr), a⟫]) := by
  let v : Vec d := WithLp.toLp 2 (x ∘ Sum.inl); let w : Vec d := WithLp.toLp 2 (x ∘ Sum.inr)
  have hS : ∀ (c : ℝ) (p q : Fin d → BlockIdx d),
      ∑ i : Fin d, x (p i) * ∑ j : Fin d, c * (a i * a j) * x (q j) =
        c * ((∑ i : Fin d, x (p i) * a i) * (∑ j : Fin d, x (q j) * a j)) := fun c p q ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [kron2_def]; simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
    outer_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_add, Finset.sum_add_distrib]
  rw [hS (P 0 0), hS (P 0 1), hS (P 1 0), hS (P 1 1),
    show ∑ i : Fin d, x (Sum.inl i) * a i = ⟪v, a⟫ from (inner_eq_sum v a).symm,
    show ∑ i : Fin d, x (Sum.inr i) * a i = ⟪w, a⟫ from (inner_eq_sum w a).symm]; ring

/-- The Kronecker product $P \otimes_k Q$ of two PSD matrices is positive semidefinite. -/
theorem kron2_posSemidef {P : Matrix (Fin 2) (Fin 2) ℝ} {Q : Mat d}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : (kron2 P Q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [isHermitian_iff_isSymm, IsSymm, kron2_transpose,
      isHermitian_iff_isSymm.mp hP.isHermitian, isHermitian_iff_isSymm.mp hQ.isHermitian])
    fun x ↦ ?_
  rw [isHermitian_eq_sum_outer hQ.isHermitian, kron2_sum_right]
  simp_rw [kron2_smul_right, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, star_trivial]
  refine Finset.sum_nonneg fun i _ ↦ ?_; rw [dotProduct_kron2_outer_self]
  have hPnn := hP.dotProduct_mulVec_nonneg
    ![⟪WithLp.toLp 2 (x ∘ Sum.inl), hQ.isHermitian.eigenvectorBasis i⟫,
      ⟪WithLp.toLp 2 (x ∘ Sum.inr), hQ.isHermitian.eigenvectorBasis i⟫]
  rw [star_trivial] at hPnn; exact mul_nonneg (hQ.eigenvalues_nonneg i) hPnn

/-- Right Loewner monotonicity of `kron2` when $P \succcurlyeq 0$. -/
theorem kron2_loewnerLE_right {P : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ Q₂ : Mat d}
    (hP : P.PosSemidef) (hQ : LoewnerLE Q₁ Q₂) : LoewnerLE (kron2 P Q₁) (kron2 P Q₂) := by
  rw [loewnerLE_iff, ← kron2_sub_right]; exact kron2_posSemidef hP ((loewnerLE_iff _ _).mp hQ)
/-- Left Loewner monotonicity of `kron2` when $Q \succcurlyeq 0$. -/
theorem kron2_loewnerLE_left {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} {Q : Mat d}
    (hP : LoewnerLE P₁ P₂) (hQ : Q.PosSemidef) : LoewnerLE (kron2 P₁ Q) (kron2 P₂ Q) := by
  rw [loewnerLE_iff, ← kron2_sub_left]; exact kron2_posSemidef ((loewnerLE_iff _ _).mp hP) hQ
/-- Joint Loewner monotonicity of `kron2` for positive semidefinite matrices. -/
theorem kron2_loewnerLE {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ Q₂ : Mat d}
    (hP₀ : P₁.PosSemidef) (hQ₀ : Q₁.PosSemidef) (hP : LoewnerLE P₁ P₂) (hQ : LoewnerLE Q₁ Q₂) :
    LoewnerLE (kron2 P₁ Q₁) (kron2 P₂ Q₂) :=
  (kron2_loewnerLE_right hP₀ hQ).trans
    (kron2_loewnerLE_left hP (LoewnerLE.posSemidef_of_nonneg hQ₀ hQ))

/-- Frobenius factorization $\langle P_1 \otimes_k Q_1, P_2 \otimes_k Q_2 \rangle = \langle P_1,
P_2 \rangle \langle Q_1, Q_2 \rangle$. -/
theorem frobInner_kron2 (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (Q₁ Q₂ : Mat d) :
    frobInner (kron2 P₁ Q₁) (kron2 P₂ Q₂) = frobInner2 P₁ P₂ * frobInner Q₁ Q₂ := by
  have hTr : ∀ A B C D : Mat d, (Matrix.fromBlocks A B C D).trace = A.trace + D.trace :=
    fun _ _ _ _ ↦ by simp [Matrix.trace, Fintype.sum_sum_type]
  rw [frobInner_def, kron2_transpose, kron2_mul, kron2_def, hTr, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, ← add_mul, frobInner2_def, frobInner_def,
    Matrix.trace_fin_two]

/-- Multiplication of block-diagonalized Kronecker sums along an orthonormal basis. -/
theorem sum_kron2_mul_sum_kron2 (e : OrthonormalBasis (Fin d) ℝ (Vec d))
    (P Q : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin d, kron2 (P i) (outer (e i) (e i))) *
        (∑ i : Fin d, kron2 (Q i) (outer (e i) (e i))) =
      ∑ i : Fin d, kron2 (P i * Q i) (outer (e i) (e i)) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [kron2_mul, outer_mul_outer, e.orthonormal.inner_eq_zero hj.symm,
      zero_smul, kron2_zero_right]) (by simp), kron2_mul, outer_mul_outer,
    real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, one_smul]

/-- Powers of block-diagonalized Kronecker sums along an orthonormal basis. -/
theorem sum_kron2_pow (e : OrthonormalBasis (Fin d) ℝ (Vec d))
    (P : Fin d → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    (∑ i : Fin d, kron2 (P i) (outer (e i) (e i))) ^ t =
      ∑ i : Fin d, kron2 (P i ^ t) (outer (e i) (e i)) := by
  induction t with
  | zero => simp_rw [pow_zero]; rw [← kron2_sum_right, sum_outer_orthonormalBasis e, kron2_one]
  | succ t ih => rw [pow_succ, ih, sum_kron2_mul_sum_kron2]; simp_rw [pow_succ]

/-- Frobenius pairing of two block-diagonalized Kronecker sums along an orthonormal basis. -/
theorem frobInner_sum_kron2 (e : OrthonormalBasis (Fin d) ℝ (Vec d))
    (P Q : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (∑ i : Fin d, kron2 (P i) (outer (e i) (e i)))
        (∑ j : Fin d, kron2 (Q j) (outer (e j) (e j))) =
      ∑ i : Fin d, frobInner2 (P i) (Q i) := by
  rw [frobInner_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_sum_right, Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [frobInner_kron2, frobInner_outer_self, quadForm_outer_self,
      e.orthonormal.inner_eq_zero hj, sq, zero_mul, mul_zero]) (by simp),
    frobInner_kron2, frobInner_outer_self, quadForm_outer_self, real_inner_self_eq_norm_sq]
  simp [e.orthonormal.1 i]

/-! ### Spectral Bounds and Moment-Implied Inequalities -/

/-- Every eigenvalue of a positive definite matrix is strictly positive. -/
theorem posDef_eigenvalues_pos {H : Mat d} (hH : H.PosDef) (i : Fin d) :
    0 < hH.isHermitian.eigenvalues i := hH.eigenvalues_pos i

/-- Spectral inverse $\mathbf{H}^{-1} = \sum_{i=1}^d \lambda_i^{-1} (e_i \otimes e_i)$. -/
theorem posDef_inv_eq_sum_outer {H : Mat d} (hH : H.PosDef) :
    H⁻¹ = ∑ i : Fin d, (hH.isHermitian.eigenvalues i)⁻¹ •
      outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i) := by
  let e := hH.isHermitian.eigenvectorBasis
  refine inv_eq_right_inv ?_; nth_rw 1 [isHermitian_eq_sum_outer hH.isHermitian]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [smul_mul_smul_comm, outer_mul_outer, e.orthonormal.inner_eq_zero hj.symm,
        zero_smul, smul_zero]) (by simp), smul_mul_smul_comm, outer_mul_outer,
      real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, one_smul,
      mul_inv_cancel₀ (posDef_eigenvalues_pos hH i).ne', one_smul]]
  exact sum_outer_orthonormalBasis e

private lemma eigenvector_norm_and_quadForm {H : Mat d} (hH : H.IsHermitian) (i : Fin d) :
    ‖hH.eigenvectorBasis i‖ = 1 ∧ quadForm H (hH.eigenvectorBasis i) = hH.eigenvalues i := by
  have hN : ‖hH.eigenvectorBasis i‖ = 1 := by simp
  have hMv : matVec H (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
    ext j; simpa [matVec_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j
  exact ⟨hN, by rw [quadForm_def, hMv, real_inner_smul_right, real_inner_self_eq_norm_sq, hN]; ring⟩

private lemma smul_eigenvalue_le_of_loewnerLE_smul_one {H : Mat d} (hH : H.PosDef) {c L : ℝ}
    (hc : LoewnerLE (c • H) (L • 1)) (i : Fin d) : c * hH.isHermitian.eigenvalues i ≤ L := by
  obtain ⟨hN, hQ⟩ := eigenvector_norm_and_quadForm hH.isHermitian i
  have hNn := quadForm_nonneg_of_posSemidef ((loewnerLE_iff _ _).mp hc)
    (hH.isHermitian.eigenvectorBasis i)
  rw [quadForm_def, matVec_sub_left, matVec_smul_left, matVec_smul_left, matVec_one,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← quadForm_def, hQ,
    real_inner_self_eq_norm_sq, hN] at hNn; linarith

/-- If $\mathbf{H} \preccurlyeq L I$ and $\mathbf{H} \succ 0$, then $\lambda_i \le L$. -/
theorem eigenvalue_le_of_loewnerLE_smul_one {H : Mat d} (hH : H.PosDef) {L : ℝ}
    (hL : LoewnerLE H (L • 1)) (i : Fin d) : hH.isHermitian.eigenvalues i ≤ L := by
  rw [← one_smul ℝ H] at hL; simpa using smul_eigenvalue_le_of_loewnerLE_smul_one hH hL i

/-- If every eigenvalue of positive definite $\mathbf{H}$ satisfies $\lambda_i \le L$, then
$\mathbf{H} \preccurlyeq L I$. -/
theorem loewnerLE_smul_one_of_eigenvalue_le {H : Mat d} (hH : H.PosDef) {L : ℝ}
    (hL : ∀ i : Fin d, hH.isHermitian.eigenvalues i ≤ L) : LoewnerLE H (L • 1) := by
  rw [loewnerLE_iff, show L • (1 : Mat d) - H = ∑ i : Fin d, (L - hH.isHermitian.eigenvalues i) •
      outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i) by
    conv_lhs => rw [← sum_outer_orthonormalBasis hH.isHermitian.eigenvectorBasis]
                rhs; rw [isHermitian_eq_sum_outer hH.isHermitian]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm]
  exact Finset.sum_induction _ (fun M : Mat d ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    PosSemidef.zero fun i _ ↦ (outer_self_posSemidef _).smul (sub_nonneg.mpr (hL i))

/-- Every eigenvalue of a PSD matrix $\mathbf{H}$ is bounded by $\mathrm{Tr}(\mathbf{H})$. -/
theorem eigenvalue_le_trace {H : Mat d} (hH : H.PosSemidef) (i : Fin d) :
    hH.isHermitian.eigenvalues i ≤ H.trace := by
  rw [hH.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun j _ ↦ hH.eigenvalues_nonneg j) (Finset.mem_univ i)

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a₀ : Ω → Vec d}

private lemma integrable_frobInner {F : Ω → Mat d} (C : Mat d) (hF : MatIntegrable μ F) :
    Integrable (fun ω ↦ frobInner C (F ω)) μ := by
  rw [show (fun ω ↦ frobInner C (F ω)) = fun ω ↦ ∑ p : Fin d, ∑ q : Fin d, C q p * F ω q p from
    funext fun ω ↦ frobInner_eq_sum _ _]
  exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hF q p).const_mul _

/-- Fourth-moment matrix integrability implies integrability of $\|a_0\|^4$. -/
theorem integrable_norm_pow_four_of_matIntegrable
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    Integrable (fun ω ↦ ‖a₀ ω‖ ^ 4) μ := by
  rw [show (fun ω ↦ ‖a₀ ω‖ ^ 4) = fun ω ↦ ∑ i : Fin d, (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) i i by
    ext ω; simpa [trace, diag_apply] using (show (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)).trace =
      ‖a₀ ω‖ ^ 4 by rw [trace_smul, outer_self_trace, smul_eq_mul]; ring).symm]
  exact integrable_finsetSum _ fun i _ ↦ hFourth i i

/-- Under a finite measure, fourth-moment matrix integrability implies integrability of
$\|a_0\|^2$. -/
theorem integrable_norm_sq_of_matIntegrable [IsFiniteMeasure μ]
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    Integrable (fun ω ↦ ‖a₀ ω‖ ^ 2) μ := by
  have hFour := integrable_norm_pow_four_of_matIntegrable hFourth
  have hM : AEStronglyMeasurable (fun ω ↦ ‖a₀ ω‖ ^ 2) μ := by
    rw [show (fun ω ↦ ‖a₀ ω‖ ^ 2) = fun ω ↦ Real.sqrt (‖a₀ ω‖ ^ 4) by
      ext ω; rw [show ‖a₀ ω‖ ^ 4 = (‖a₀ ω‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hFour.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hFour).mono' hM (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖‖a₀ ω‖ ^ 2‖ ≤ 1 + ‖a₀ ω‖ ^ 4; rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖a₀ ω‖ ^ 2 - 1)]

/-- Fourth-moment matrix integrability implies integrability of fourth-order monomials. -/
theorem integrable_entry_mul_four_of_matIntegrable
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) (i j k l : Fin d) :
    Integrable (fun ω ↦ a₀ ω i * a₀ ω j * a₀ ω k * a₀ ω l) μ := by
  have hFour := integrable_norm_pow_four_of_matIntegrable hFourth
  have hM : AEStronglyMeasurable (fun ω ↦ a₀ ω i * a₀ ω j * a₀ ω k * a₀ ω l) μ := by
    rw [show (fun ω ↦ a₀ ω i * a₀ ω j * a₀ ω k * a₀ ω l) = fun ω ↦
        ((‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) i j * (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) k l) *
          (‖a₀ ω‖ ^ 4)⁻¹ by
      ext ω; by_cases h0 : ‖a₀ ω‖ = 0
      · have hZ : ∀ r : Fin d, a₀ ω r = 0 := fun r ↦ by simp [norm_eq_zero.mp h0]
        simp [h0, hZ]
      · simp only [Matrix.smul_apply, smul_eq_mul, outer_apply]; field_simp [pow_ne_zero 4 h0]]
    exact ((hFourth i j).aemeasurable.mul (hFourth k l).aemeasurable |>.mul
      hFour.aemeasurable.inv).aestronglyMeasurable
  refine hFour.mono' hM (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hC : ∀ r : Fin d, |a₀ ω r| ≤ ‖a₀ ω‖ := fun r ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a₀ ω) r
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  calc |a₀ ω i| * |a₀ ω j| * |a₀ ω k| * |a₀ ω l|
      ≤ ‖a₀ ω‖ * ‖a₀ ω‖ * ‖a₀ ω‖ * ‖a₀ ω‖ := by gcongr <;> exact hC _
    _ = ‖a₀ ω‖ ^ 4 := by ring

section
variable [IsProbabilityMeasure μ]

/-- Under `HasFourthMoment`, $\mathrm{Tr}(\mathbf{H}) \le R^2$ when $\mathrm{Tr}(\mathbf{H}) >
0$. -/
theorem trace_covMatrix_le_of_hasFourthMoment {R : ℝ}
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hR : HasFourthMoment μ a₀ R) (hTr : 0 < (covMatrix μ a₀).trace) :
    (covMatrix μ a₀).trace ≤ R ^ 2 := by
  have h4 : ∀ ω, (‖a₀ ω‖ ^ 2) ^ 2 = ‖a₀ ω‖ ^ 4 := fun _ ↦ by ring
  have hTrEq : (covMatrix μ a₀).trace = ∫ ω, ‖a₀ ω‖ ^ 2 ∂μ := by
    rw [covMatrix_def, expectMat_trace μ hCov]; simp_rw [outer_self_trace]
  have hMono := LoewnerLE.trace_mono ((hasFourthMoment_iff μ a₀ R).mp hR)
  rw [expectMat_trace μ hFourth, trace_smul, smul_eq_mul,
    show (fun ω ↦ (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)).trace) = fun ω ↦ ‖a₀ ω‖ ^ 4 by
      ext ω; rw [trace_smul, outer_self_trace, smul_eq_mul]; ring] at hMono
  have hCS := sq_integral_le_integral_sq (integrable_norm_sq_of_matIntegrable hFourth)
    (by simpa only [h4] using integrable_norm_pow_four_of_matIntegrable hFourth)
  simp_rw [h4] at hCS; rw [← hTrEq] at hCS; nlinarith [hCS.trans hMono]

/-- Under `HasFourthMoment` and positive definiteness, $\mathbf{H} \preccurlyeq R^2 I$. -/
theorem loewnerLE_covMatrix_of_hasFourthMoment {R : ℝ}
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hR : HasFourthMoment μ a₀ R) (hPos : (covMatrix μ a₀).PosDef) :
    LoewnerLE (covMatrix μ a₀) (R ^ 2 • 1) := by
  refine loewnerLE_smul_one_of_eigenvalue_le hPos fun i ↦ ?_
  let v := hPos.isHermitian.eigenvectorBasis i
  obtain ⟨hNormV, hEig⟩ := eigenvector_norm_and_quadForm hPos.isHermitian i
  have hIntSq := integrable_inner_sq_of_matIntegrable_outer hCov v
  have hFrobInt := integrable_frobInner (outer v v) hFourth
  have hPoint : ∀ ω, (⟪v, a₀ ω⟫ ^ 2) ^ 2 ≤
      frobInner (outer v v) (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) := fun ω ↦ by
    have hLe : ⟪a₀ ω, v⟫ ^ 2 ≤ ‖a₀ ω‖ ^ 2 := by
      rw [real_inner_comm, ← sq_abs ⟪v, a₀ ω⟫]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by calc |⟪v, a₀ ω⟫| ≤ ‖v‖ * ‖a₀ ω‖ := abs_real_inner_le_norm v (a₀ ω)
              _ = ‖a₀ ω‖ := by rw [hNormV, one_mul]) 2
    rw [frobInner_smul_right, frobInner_outer_self, quadForm_outer_self, real_inner_comm, sq]
    exact mul_le_mul_of_nonneg_right hLe (sq_nonneg _)
  have hIntFour : Integrable (fun ω ↦ (⟪v, a₀ ω⟫ ^ 2) ^ 2) μ :=
    hFrobInt.mono' (hIntSq.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint ω)
  have hCS := sq_integral_le_integral_sq hIntSq hIntFour
  rw [← quadForm_covMatrix μ a₀ hCov v, hEig] at hCS
  have hMono := LoewnerLE.frobInner_mono_right (outer_self_posSemidef v)
    ((hasFourthMoment_iff μ a₀ R).mp hR)
  rw [expectMat_frobInner_right μ (outer v v) hFourth, frobInner_smul_right,
    frobInner_comm (outer v v) (covMatrix μ a₀), frobInner_outer_self, hEig] at hMono
  nlinarith [posDef_eigenvalues_pos hPos i,
    hCS.trans ((integral_mono hIntFour hFrobInt hPoint).trans hMono)]

/-- Under `HasUniformKurtosis`, $\kappa \ge 1$ whenever $\mathrm{Tr}(\mathbf{H}) > 0$. -/
theorem one_le_kurtosis_of_hasUniformKurtosis {κ : ℝ}
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hKurt : HasUniformKurtosis μ a₀ κ) (hTr : 0 < (covMatrix μ a₀).trace) : 1 ≤ κ := by
  have hK1 := (hasUniformKurtosis_iff μ a₀ κ).mp hKurt (1 : Mat d) PosSemidef.one
  simp only [quadForm_one, one_mul] at hK1
  have hMono := LoewnerLE.trace_mono hK1
  rw [expectMat_trace μ hFourth, trace_smul, smul_eq_mul] at hMono
  have h0 : 0 ≤ ∫ ω, (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)).trace ∂μ :=
    integral_nonneg fun ω ↦ by rw [trace_smul, outer_self_trace, smul_eq_mul]; positivity
  have hNn : 0 ≤ κ * (covMatrix μ a₀).trace := by nlinarith [h0.trans hMono]
  have hTrLe := trace_covMatrix_le_of_hasFourthMoment hCov hFourth
    ((hasFourthMoment_iff μ a₀ (Real.sqrt (κ * (covMatrix μ a₀).trace))).mpr
      (by rwa [Real.sq_sqrt hNn])) hTr
  rw [Real.sq_sqrt hNn] at hTrLe; nlinarith

/-- Under positive definiteness of $\mathbf{H}$ and $d > 0$, $\tilde{\kappa} \ge d$. -/
theorem dim_le_statConditionNumber (hd : 0 < d) {κTil : ℝ}
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hStatInt : MatIntegrable μ
      (fun ω ↦ quadForm (covMatrix μ a₀)⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)))
    (hStat : HasStatConditionNumber μ a₀ κTil) (hPos : (covMatrix μ a₀).PosDef) :
    (d : ℝ) ≤ κTil := by
  let H := covMatrix μ a₀
  have hFrobH : frobInner H⁻¹ H = (d : ℝ) := by
    rw [frobInner_def, isHermitian_iff_isSymm.mp hPos.inv.isHermitian,
      nonsing_inv_mul H ((isUnit_iff_isUnit_det H).mp hPos.isUnit)]; simp [trace]
  have hSq : ∀ ω, frobInner H⁻¹ (quadForm (covMatrix μ a₀)⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)) =
      quadForm H⁻¹ (a₀ ω) ^ 2 := fun ω ↦ by rw [frobInner_smul_right, frobInner_outer_self, sq]
  have hCS := sq_integral_le_integral_sq
    (by simpa only [frobInner_outer_self] using integrable_frobInner H⁻¹ hCov)
    (by simpa only [hSq] using integrable_frobInner H⁻¹ hStatInt)
  have h1 := expectMat_frobInner_right μ H⁻¹ hCov
  rw [← covMatrix_def, hFrobH] at h1; simp only [frobInner_outer_self] at h1
  have hMono := LoewnerLE.frobInner_mono_right hPos.posSemidef.inv
    ((hasStatConditionNumber_iff μ a₀ κTil).mp hStat)
  rw [expectMat_frobInner_right μ H⁻¹ hStatInt, frobInner_smul_right, hFrobH] at hMono
  simp only [hSq] at hMono; rw [← h1] at hCS
  nlinarith [Nat.cast_pos (α := ℝ).mpr hd, hCS.trans hMono]
end
end

/-! ### Canonical Block Matrices -/

/-- Expected transition block matrix $\mathcal{A} = \begin{bmatrix} I - \beta \mathbf{H} &
I - \beta \mathbf{H} \\ -\alpha \mathbf{H} & I - \alpha \mathbf{H} \end{bmatrix}$. -/
def meanA (α β : ℝ) (H : Mat d) : BlockMat d :=
  Matrix.fromBlocks (1 - β • H) (1 - β • H) (-(α • H)) (1 - α • H)
theorem meanA_def (α β : ℝ) (H : Mat d) :
    meanA α β H = Matrix.fromBlocks (1 - β • H) (1 - β • H) (-(α • H)) (1 - α • H) := by rfl

private lemma fromBlocks_sub_stepWeightMat (α β : ℝ) (Q : Mat d) :
    Matrix.fromBlocks (1 - β • Q) (1 - β • Q) (-(α • Q)) (1 - α • Q) =
      Matrix.fromBlocks 1 1 0 1 - kron2 (stepWeightMat α β)ᵀ Q := by
  rw [kron2_def, fromBlocks_sub]; simp
private lemma expectMat_kron2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (F : Ω → Mat d) :
    expectMat μ (fun ω ↦ kron2 P (F ω)) = kron2 P (expectMat μ F) := by
  ext (i | i) (j | j) <;> simp [expectMat_apply, kron2_def, integral_const_mul]

/-- Expectation of the random transition matrix: $\mathbb{E}[\mathcal{J}] = \mathcal{A}$. -/
theorem expectMat_randJ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a₀ : Ω → Vec d) (α β : ℝ) (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω))) :
    expectMat μ (fun ω ↦ randJ α β (a₀ ω)) = meanA α β (covMatrix μ a₀) := by
  have hK : MatIntegrable μ (fun ω ↦ kron2 (stepWeightMat α β)ᵀ (outer (a₀ ω) (a₀ ω))) := by
    rintro (i | i) (j | j) <;> simpa [kron2_def] using (hCov i j).const_mul _
  have hC : MatIntegrable μ (fun _ : Ω ↦ (Matrix.fromBlocks 1 1 0 1 : BlockMat d)) :=
    fun _ _ ↦ integrable_const _
  rw [funext fun ω ↦ (randJ_def α β (a₀ ω)).trans (fromBlocks_sub_stepWeightMat α β _),
    expectMat_sub μ hC hK, expectMat_const, expectMat_kron2, ← covMatrix_def,
    meanA_def, fromBlocks_sub_stepWeightMat]

/-- Spectral diagonalization $\mathcal{A} = \sum_i \Gamma(\alpha\lambda_i, \beta\lambda_i)
\otimes_k (e_i \otimes e_i)$. -/
theorem meanA_eq_sum_kron2 (α β : ℝ) {H : Mat d} (hH : H.IsHermitian) :
    meanA α β H = ∑ i : Fin d,
      kron2 (gammaMat (α * hH.eigenvalues i) (β * hH.eigenvalues i))
        (outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i)) := by
  rw [meanA_def, fromBlocks_sub_stepWeightMat, kron2_eq_sum_outer (stepWeightMat α β)ᵀ hH,
    show Matrix.fromBlocks (1 : Mat d) 1 0 1 =
      ∑ i : Fin d, kron2 (Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 0 then 0 else 1)
        (outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i)) by
      rw [← kron2_sum_right, sum_outer_orthonormalBasis hH.eigenvectorBasis, kron2_def]
      simp [Matrix.of_apply], ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← kron2_sub_left]; congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring

/-- Spectral power formula $\mathcal{A}^t = \sum_i \Gamma(\alpha\lambda_i, \beta\lambda_i)^t
\otimes_k (e_i \otimes e_i)$. -/
theorem meanA_pow_eq_sum_kron2 (α β : ℝ) {H : Mat d} (hH : H.IsHermitian) (t : ℕ) :
    meanA α β H ^ t = ∑ i : Fin d,
      kron2 (gammaMat (α * hH.eigenvalues i) (β * hH.eigenvalues i) ^ t)
        (outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i)) := by
  rw [meanA_eq_sum_kron2 α β hH, sum_kron2_pow]

/-- Excess-risk block matrix $\Upsilon(\mathbf{H}) = \mathbf{1}_{2 \times 2} \otimes_k H$. -/
def upsilonMat (H : Mat d) : BlockMat d := kron2 onesMat2 H
theorem upsilonMat_def (H : Mat d) : upsilonMat H = kron2 onesMat2 H := by rfl
theorem upsilonMat_eq_fromBlocks (H : Mat d) : upsilonMat H = Matrix.fromBlocks H H H H := by
  rw [upsilonMat_def, kron2_def]; simp [onesMat2_apply]
theorem isSymm_upsilonMat {H : Mat d} (hH : H.IsSymm) : (upsilonMat H).IsSymm := by
  rw [upsilonMat_def, IsSymm, kron2_transpose, show onesMat2ᵀ = onesMat2 by ext i j; simp, hH]
theorem posSemidef_upsilonMat {H : Mat d} (hH : H.PosSemidef) : (upsilonMat H).PosSemidef := by
  rw [upsilonMat_def]; exact kron2_posSemidef (fin2_posSemidef_of_nonneg rfl fun x ↦ by
    simp; nlinarith [sq_nonneg (x 0 + x 1)]) hH
theorem upsilonMat_eq_sum_kron2 {H : Mat d} (hH : H.IsHermitian) :
    upsilonMat H = ∑ i : Fin d, kron2 (hH.eigenvalues i • onesMat2)
      (outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i)) := by
  rw [upsilonMat_def, kron2_eq_sum_outer onesMat2 hH]
theorem frobInner_upsilonMat_fromBlocks (H P Q R S : Mat d) :
    frobInner (upsilonMat H) (Matrix.fromBlocks P Q R S) = frobInner H (P + Q + R + S) := by
  rw [upsilonMat_eq_fromBlocks, frobInner_fromBlocks_same]
theorem frobInner_upsilonMat_outerBlock (H : Mat d) (v w : Vec d) :
    frobInner (upsilonMat H) (outerBlock (toBlockVec v w) (toBlockVec v w)) =
      quadForm H (v + w) := by rw [upsilonMat_eq_fromBlocks, frobInner_fromBlocks_outerBlock]

/-- Noise covariance block matrix $\Xi(\alpha, \beta, \mathbf{H}) = \aleph(\alpha, \beta)
\otimes_k \mathbf{H}$. -/
def xiMat (α β : ℝ) (H : Mat d) : BlockMat d := kron2 (alephMat α β) H
theorem xiMat_def (α β : ℝ) (H : Mat d) : xiMat α β H = kron2 (alephMat α β) H := by rfl
theorem xiMat_eq_fromBlocks (α β : ℝ) (H : Mat d) :
    xiMat α β H = Matrix.fromBlocks (β ^ 2 • H) ((β * α) • H) ((β * α) • H) (α ^ 2 • H) := by
  rw [xiMat_def, kron2_def]; simp
theorem isSymm_xiMat (α β : ℝ) {H : Mat d} (hH : H.IsSymm) : (xiMat α β H).IsSymm := by
  rw [xiMat_def, IsSymm, kron2_transpose,
    show (alephMat α β)ᵀ = alephMat α β by ext i j; fin_cases i <;> fin_cases j <;> simp, hH]
theorem posSemidef_xiMat (α β : ℝ) {H : Mat d} (hH : H.PosSemidef) : (xiMat α β H).PosSemidef := by
  rw [xiMat_def]; exact kron2_posSemidef (fin2_posSemidef_of_nonneg rfl fun x ↦ by
    simp; nlinarith [sq_nonneg (β * x 0 + α * x 1)]) hH
theorem xiMat_eq_sum_kron2 (α β : ℝ) {H : Mat d} (hH : H.IsHermitian) :
    xiMat α β H = ∑ i : Fin d, kron2 (hH.eigenvalues i • alephMat α β)
      (outer (hH.eigenvectorBasis i) (hH.eigenvectorBasis i)) := by
  rw [xiMat_def, kron2_eq_sum_outer (alephMat α β) hH]

/-- Inverse-Hessian potential block matrix $\mathrm{diag}(0, \alpha^{-2}) \otimes_k H^{-1}$. -/
def invAlpha2HInv (α : ℝ) (H : Mat d) : BlockMat d := kron2 (invA2Mat α) H⁻¹
theorem invAlpha2HInv_def (α : ℝ) (H : Mat d) :
    invAlpha2HInv α H = kron2 (invA2Mat α) H⁻¹ := by rfl
theorem invAlpha2HInv_eq_fromBlocks (α : ℝ) (H : Mat d) :
    invAlpha2HInv α H = Matrix.fromBlocks 0 0 0 ((1 / α ^ 2) • H⁻¹) := by
  rw [invAlpha2HInv_def, kron2_def]; simp
theorem posSemidef_invAlpha2HInv (α : ℝ) {H : Mat d} (hH : H.PosSemidef) :
    (invAlpha2HInv α H).PosSemidef := by
  rw [invAlpha2HInv_def]; exact kron2_posSemidef (fin2_posSemidef_of_nonneg rfl fun x ↦ by
    simp only [invA2Mat_apply_zero_zero, invA2Mat_apply_zero_one, invA2Mat_apply_one_one,
      zero_mul, mul_zero, add_zero, zero_add]; positivity) hH.inv
theorem invAlpha2HInv_eq_sum_kron2 (α : ℝ) {H : Mat d} (hH : H.PosDef) :
    invAlpha2HInv α H = ∑ i : Fin d, kron2 ((hH.isHermitian.eigenvalues i)⁻¹ • invA2Mat α)
      (outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i)) := by
  rw [invAlpha2HInv_def]; conv_lhs => rw [posDef_inv_eq_sum_outer hH]
  rw [kron2_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [kron2_smul_right, ← kron2_smul_left]

/-- Exact pairing $\langle \mathrm{diag}(0, \alpha^{-2} \mathbf{H}^{-1}), \Xi \rangle = d$. -/
theorem frobInner_invAlpha2HInv_xiMat {α : ℝ} (β : ℝ) {H : Mat d} (hα : α ≠ 0) (hH : H.PosDef) :
    frobInner (invAlpha2HInv α H) (xiMat α β H) = (d : ℝ) := by
  rw [invAlpha2HInv_def, xiMat_def, frobInner_kron2, frobInner2_invA2Mat, alephMat_apply_one_one,
    show (1 / α ^ 2) * α ^ 2 = 1 by field_simp [hα], one_mul, frobInner_def,
    isHermitian_iff_isSymm.mp hH.inv.isHermitian,
    nonsing_inv_mul H ((isUnit_iff_isUnit_det H).mp hH.isUnit)]; simp [trace]

/-- Closed-form inverse $(I - \mathcal{A})^{-1} = \begin{bmatrix} I & \alpha^{-1} \mathbf{H}^{-1}
(I - \beta \mathbf{H}) \\ -I & \frac{\beta}{\alpha} I \end{bmatrix}$. -/
def oneSubMeanAInv (α β : ℝ) (H : Mat d) : BlockMat d :=
  Matrix.fromBlocks 1 ((1 / α) • H⁻¹ * (1 - β • H)) (-1) ((β / α) • 1)
theorem oneSubMeanAInv_def (α β : ℝ) (H : Mat d) :
    oneSubMeanAInv α β H =
      Matrix.fromBlocks 1 ((1 / α) • H⁻¹ * (1 - β • H)) (-1) ((β / α) • 1) := by rfl

/-- Right-inverse identity $(I - \mathcal{A})(I - \mathcal{A})^{-1} = I$. -/
theorem one_sub_meanA_mul_oneSubMeanAInv {α : ℝ} (β : ℝ) {H : Mat d} (hα : α ≠ 0) (hH : H.PosDef) :
    (1 - meanA α β H) * oneSubMeanAInv α β H = 1 := by
  have hMul : H * H⁻¹ = 1 := mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH.isUnit)
  rw [meanA_def, oneSubMeanAInv_def, ← fromBlocks_one, fromBlocks_sub, fromBlocks_multiply]
  simp only [sub_sub_cancel, zero_sub, neg_neg, Matrix.mul_one, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hMul, Matrix.one_mul,
    add_sub_cancel]
  rw [show 1 / α * β = β / α by ring,
    show (β / α) • (1 - β • H) + (β / α) • -(1 - β • H) = 0 by
      rw [← smul_add, add_neg_cancel, smul_zero],
    add_neg_cancel, one_div_mul_cancel hα, one_smul, div_mul_cancel₀ _ hα,
    sub_add_cancel, fromBlocks_one]

/-- Left-inverse identity $(I - \mathcal{A})^{-1}(I - \mathcal{A}) = I$. -/
theorem oneSubMeanAInv_mul_one_sub_meanA {α : ℝ} (β : ℝ) {H : Mat d} (hα : α ≠ 0) (hH : H.PosDef) :
    oneSubMeanAInv α β H * (1 - meanA α β H) = 1 :=
  mul_eq_one_comm.mp (one_sub_meanA_mul_oneSubMeanAInv β hα hH)

/-- Geometric series $\sum_{k=0}^{n-1} \mathcal{A}^k = (I-\mathcal{A})^{-1}(I-\mathcal{A}^n)$. -/
theorem sum_range_meanA_pow {α : ℝ} (β : ℝ) {H : Mat d} (hα : α ≠ 0) (hH : H.PosDef) (n : ℕ) :
    ∑ k ∈ Finset.range n, meanA α β H ^ k = oneSubMeanAInv α β H * (1 - meanA α β H ^ n) := by
  have hG : (1 - meanA α β H) * ∑ k ∈ Finset.range n, meanA α β H ^ k = 1 - meanA α β H ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ', sub_mul, Matrix.one_mul,
        sub_add_sub_cancel]
  calc ∑ k ∈ Finset.range n, meanA α β H ^ k
      = (oneSubMeanAInv α β H * (1 - meanA α β H)) * ∑ k ∈ Finset.range n, meanA α β H ^ k := by
          rw [oneSubMeanAInv_mul_one_sub_meanA β hα hH, Matrix.one_mul]
    _ = oneSubMeanAInv α β H * (1 - meanA α β H ^ n) := by rw [Matrix.mul_assoc, hG]

/-- Conjugation identity $(I - \mathcal{A}^\top)^{-1} \Upsilon(\mathbf{H}) (I - \mathcal{A})^{-1}
= \mathrm{diag}(0, \alpha^{-2} \mathbf{H}^{-1})$. -/
theorem oneSubMeanAInv_transpose_mul_upsilonMat_mul (α β : ℝ) {H : Mat d} (hH : H.PosDef) :
    (oneSubMeanAInv α β H)ᵀ * upsilonMat H * oneSubMeanAInv α β H = invAlpha2HInv α H := by
  have hMulR : H * H⁻¹ = 1 := mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hRight : upsilonMat H * oneSubMeanAInv α β H =
      Matrix.fromBlocks 0 ((1 / α) • 1) 0 ((1 / α) • 1) := by
    rw [upsilonMat_eq_fromBlocks, oneSubMeanAInv_def, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_neg, add_neg_cancel, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hMulR, Matrix.one_mul, smul_sub, smul_smul]
    rw [show 1 / α * β = β / α by ring, sub_add_cancel]
  rw [Matrix.mul_assoc, hRight, oneSubMeanAInv_def, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_one, transpose_neg, transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_sub, (isHermitian_iff_isSymm.mp hH.isHermitian).eq,
    (isHermitian_iff_isSymm.mp hH.inv.isHermitian).eq, Matrix.mul_zero, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, sub_mul, hMulR, smul_sub, smul_smul,
    sub_zero, add_zero]
  rw [show (1 / α) • (1 : Mat d) + (1 / α) • -1 = 0 by rw [← smul_add, add_neg_cancel, smul_zero],
    show (1 / α * (1 / α)) • H⁻¹ - (1 / α * (1 / α * β)) • 1 + (1 / α * (β / α)) • (1 : Mat d) =
      (1 / α ^ 2) • H⁻¹ by
    rw [show 1 / α * (1 / α * β) = 1 / α * (β / α) by ring, sub_add_cancel,
      show 1 / α * (1 / α) = 1 / α ^ 2 by ring], invAlpha2HInv_eq_fromBlocks]

/-! ### Linear Matrix Operators (Definition 9, Lemma 10, Remark 11, Mini-Batch) -/

section
variable {Ω : Type*} [MeasurableSpace Ω]

section
variable (μ : Measure Ω) (a₀ : Ω → Vec d)
/-- Second-moment operator
$\mathcal{T} \circ \Theta = \mathbb{E}[\mathcal{J}\Theta\mathcal{J}^\top]$. -/
def opT (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat μ (fun ω ↦ randJ α β (a₀ ω) * Θ * (randJ α β (a₀ ω))ᵀ)
theorem opT_def (α β : ℝ) (Θ : BlockMat d) :
    opT μ a₀ α β Θ = expectMat μ (fun ω ↦ randJ α β (a₀ ω) * Θ * (randJ α β (a₀ ω))ᵀ) := by rfl
/-- Multiplicative noise operator
$\mathcal{M} \circ \Theta =
\mathbb{E}[(\mathcal{J}-\mathcal{A})\Theta(\mathcal{J}-\mathcal{A})^\top]$. -/
def opM (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat μ (fun ω ↦ (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀)) * Θ *
    (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ)
theorem opM_def (α β : ℝ) (Θ : BlockMat d) :
    opM μ a₀ α β Θ = expectMat μ (fun ω ↦ (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀)) * Θ *
      (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ) := by rfl
/-- Adjoint second-moment operator
$\mathcal{T}^\top \circ \Theta = \mathbb{E}[\mathcal{J}^\top\Theta\mathcal{J}]$. -/
def opTAdj (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat μ (fun ω ↦ (randJ α β (a₀ ω))ᵀ * Θ * randJ α β (a₀ ω))
theorem opTAdj_def (α β : ℝ) (Θ : BlockMat d) :
    opTAdj μ a₀ α β Θ = expectMat μ (fun ω ↦ (randJ α β (a₀ ω))ᵀ * Θ * randJ α β (a₀ ω)) := by rfl
/-- Adjoint multiplicative noise operator
$\mathcal{M}^\top \circ \Theta =
\mathbb{E}[(\mathcal{J}-\mathcal{A})^\top\Theta(\mathcal{J}-\mathcal{A})]$. -/
def opMAdj (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat μ (fun ω ↦ (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ * Θ *
    (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀)))
theorem opMAdj_def (α β : ℝ) (Θ : BlockMat d) :
    opMAdj μ a₀ α β Θ = expectMat μ (fun ω ↦ (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ *
      Θ * (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))) := by rfl
end

/-- Mean transition operator
$\widetilde{\mathcal{T}} \circ \Theta = \mathcal{A}\Theta\mathcal{A}^\top$. -/
def opTil (H : Mat d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d := meanA α β H * Θ * (meanA α β H)ᵀ
theorem opTil_def (H : Mat d) (α β : ℝ) (Θ : BlockMat d) :
    opTil H α β Θ = meanA α β H * Θ * (meanA α β H)ᵀ := by rfl
/-- Adjoint mean operator
$\widetilde{\mathcal{T}}^\top \circ \Theta = \mathcal{A}^\top\Theta\mathcal{A}$. -/
def opTilAdj (H : Mat d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d := (meanA α β H)ᵀ * Θ * meanA α β H
theorem opTilAdj_def (H : Mat d) (α β : ℝ) (Θ : BlockMat d) :
    opTilAdj H α β Θ = (meanA α β H)ᵀ * Θ * meanA α β H := by rfl

private lemma matIntegrable_mul_const_mul {μ : Measure Ω} {F G : Ω → BlockMat d} (Θ : BlockMat d)
    (hFG : ∀ i k l j, Integrable (fun ω ↦ F ω i k * G ω l j) μ) :
    MatIntegrable μ (fun ω ↦ F ω * Θ * G ω) := fun i j ↦ by
  simp only [Matrix.mul_apply]
  refine integrable_finsetSum _ fun l _ ↦ ?_; simp_rw [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun k _ ↦ by
    simpa only [mul_left_comm (F _ i k) (Θ k l) (G _ l j)] using (hFG i k l j).const_mul (Θ k l)

private lemma randJ_sub_entry_eq (α β : ℝ) (B : BlockMat d) (a : Vec d) (i k : BlockIdx d) :
    (randJ α β a - B) i k = (randJ α β (0 : Vec d) - B) i k +
      (if i.isLeft then -β else -α) * (a (Sum.elim id id i) * a (Sum.elim id id k)) := by
  simp_rw [Matrix.sub_apply, randJ_def]
  rcases i with i | i <;> rcases k with k | k <;>
    simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      outer_apply] <;> ring

private lemma integrable_randJ_sub_entry_mul {μ : Measure Ω} [IsFiniteMeasure μ] {a₀ : Ω → Vec d}
    (α β : ℝ) (B₁ B₂ : BlockMat d) (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) (i k l j : BlockIdx d) :
    Integrable (fun ω ↦ (randJ α β (a₀ ω) - B₁) i k * (randJ α β (a₀ ω) - B₂) l j) μ := by
  let ca := (randJ α β (0 : Vec d) - B₁) i k; let cb := (randJ α β (0 : Vec d) - B₂) l j
  let ka : ℝ := if i.isLeft then -β else -α; let kb : ℝ := if l.isLeft then -β else -α
  let i' := Sum.elim id id i; let k' := Sum.elim id id k
  let l' := Sum.elim id id l; let j' := Sum.elim id id j
  rw [show (fun ω ↦ (randJ α β (a₀ ω) - B₁) i k * (randJ α β (a₀ ω) - B₂) l j) =
      fun ω ↦ (ca * cb) + (ca * kb) * (a₀ ω l' * a₀ ω j') + (ka * cb) * (a₀ ω i' * a₀ ω k') +
        (ka * kb) * (a₀ ω i' * a₀ ω k' * a₀ ω l' * a₀ ω j') from
    funext fun ω ↦ by rw [randJ_sub_entry_eq α β B₁, randJ_sub_entry_eq α β B₂]; ring]
  exact (((integrable_const _).add ((hCov l' j').const_mul _)).add ((hCov i' k').const_mul _)).add
    ((integrable_entry_mul_four_of_matIntegrable hFourth i' k' l' j').const_mul _)

private lemma matIntegrable_randJ {μ : Measure Ω} [IsProbabilityMeasure μ] {a₀ : Ω → Vec d}
    (α β : ℝ) (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω))) :
    MatIntegrable μ (fun ω ↦ randJ α β (a₀ ω)) := by
  rintro (i | i) (k | k) <;> simp only [randJ_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]
  · exact (integrable_const _).sub ((hCov i k).const_mul β)
  · exact (integrable_const _).sub ((hCov i k).const_mul β)
  · exact ((hCov i k).const_mul α).neg
  · exact (integrable_const _).sub ((hCov i k).const_mul α)

section
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {a₀ : Ω → Vec d} (α β : ℝ)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
include hCov hFourth

private lemma matIntegrable_randJ_sub_quad (B : BlockMat d) (tL tR : Bool) (Θ : BlockMat d) :
    MatIntegrable μ (fun ω ↦ (if tL then (randJ α β (a₀ ω) - B)ᵀ else randJ α β (a₀ ω) - B) *
      Θ * (if tR then (randJ α β (a₀ ω) - B)ᵀ else randJ α β (a₀ ω) - B)) :=
  matIntegrable_mul_const_mul Θ fun i k l j ↦ by
    cases tL <;> cases tR <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply]
    · exact integrable_randJ_sub_entry_mul α β B B hCov hFourth i k l j
    · exact integrable_randJ_sub_entry_mul α β B B hCov hFourth i k j l
    · exact integrable_randJ_sub_entry_mul α β B B hCov hFourth k i l j
    · exact integrable_randJ_sub_entry_mul α β B B hCov hFourth k i j l

theorem matIntegrable_randJ_mul_transpose (Θ : BlockMat d) :
    MatIntegrable μ (fun ω ↦ randJ α β (a₀ ω) * Θ * (randJ α β (a₀ ω))ᵀ) := by
  simpa using matIntegrable_randJ_sub_quad α β hCov hFourth 0 false true Θ
theorem matIntegrable_randJ_sub_meanA_mul_transpose (Θ : BlockMat d) :
    MatIntegrable μ (fun ω ↦ (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀)) * Θ *
      (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ) := by
  simpa using matIntegrable_randJ_sub_quad α β hCov hFourth (meanA α β (covMatrix μ a₀))
    false true Θ
theorem matIntegrable_randJ_transpose_mul (Θ : BlockMat d) :
    MatIntegrable μ (fun ω ↦ (randJ α β (a₀ ω))ᵀ * Θ * randJ α β (a₀ ω)) := by
  simpa using matIntegrable_randJ_sub_quad α β hCov hFourth 0 true false Θ
theorem matIntegrable_randJ_sub_meanA_transpose_mul (Θ : BlockMat d) :
    MatIntegrable μ (fun ω ↦ (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ * Θ *
      (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))) := by
  simpa using matIntegrable_randJ_sub_quad α β hCov hFourth (meanA α β (covMatrix μ a₀))
    true false Θ
end

section
variable {n : Type*} [Fintype n] (μ : Measure Ω)

private lemma bilinOp_add (F G : Ω → Matrix n n ℝ) (A B : Matrix n n ℝ)
    (hA : MatIntegrable μ (fun ω ↦ F ω * A * G ω)) (hB : MatIntegrable μ (fun ω ↦ F ω * B * G ω)) :
    expectMat μ (fun ω ↦ F ω * (A + B) * G ω) =
      expectMat μ (fun ω ↦ F ω * A * G ω) + expectMat μ (fun ω ↦ F ω * B * G ω) := by
  simpa [Matrix.mul_add, Matrix.add_mul] using expectMat_add μ hA hB
private lemma bilinOp_sub (F G : Ω → Matrix n n ℝ) (A B : Matrix n n ℝ)
    (hA : MatIntegrable μ (fun ω ↦ F ω * A * G ω)) (hB : MatIntegrable μ (fun ω ↦ F ω * B * G ω)) :
    expectMat μ (fun ω ↦ F ω * (A - B) * G ω) =
      expectMat μ (fun ω ↦ F ω * A * G ω) - expectMat μ (fun ω ↦ F ω * B * G ω) := by
  simpa [Matrix.mul_sub, Matrix.sub_mul] using expectMat_sub μ hA hB
private lemma bilinOp_smul (F G : Ω → Matrix n n ℝ) (c : ℝ) (A : Matrix n n ℝ) :
    expectMat μ (fun ω ↦ F ω * (c • A) * G ω) = c • expectMat μ (fun ω ↦ F ω * A * G ω) := by
  simpa [Matrix.mul_smul, Matrix.smul_mul] using expectMat_smul μ c (fun ω ↦ F ω * A * G ω)
private lemma bilinOp_sum {ι : Type*} (F G : Ω → Matrix n n ℝ) (s : Finset ι)
    (f : ι → Matrix n n ℝ) (hf : ∀ i ∈ s, MatIntegrable μ (fun ω ↦ F ω * f i * G ω)) :
    expectMat μ (fun ω ↦ F ω * (∑ i ∈ s, f i) * G ω) =
      ∑ i ∈ s, expectMat μ (fun ω ↦ F ω * f i * G ω) := by
  simpa [Matrix.mul_sum, Matrix.sum_mul] using expectMat_sum μ s (fun i ω ↦ F ω * f i * G ω) hf
private lemma conjOp_isSymm (K : Ω → Matrix n n ℝ) {Θ : Matrix n n ℝ} (hΘ : Θ.IsSymm) :
    (expectMat μ (fun ω ↦ K ω * Θ * (K ω)ᵀ)).IsSymm := by
  rw [IsSymm, expectMat_transpose]; congr 1; funext ω
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hΘ.eq]
private lemma conjOpAdj_isSymm (K : Ω → Matrix n n ℝ) {Θ : Matrix n n ℝ} (hΘ : Θ.IsSymm) :
    (expectMat μ (fun ω ↦ (K ω)ᵀ * Θ * K ω)).IsSymm := by
  rw [IsSymm, expectMat_transpose]; congr 1; funext ω
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hΘ.eq]
private lemma conjOp_posSemidef (K : Ω → Matrix n n ℝ) {Θ : Matrix n n ℝ}
    (hInt : MatIntegrable μ (fun ω ↦ K ω * Θ * (K ω)ᵀ)) (hΘ : Θ.PosSemidef) :
    (expectMat μ (fun ω ↦ K ω * Θ * (K ω)ᵀ)).PosSemidef :=
  expectMat_posSemidef μ (fun ω ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using hΘ.mul_mul_conjTranspose_same (K ω)) hInt
private lemma conjOpAdj_posSemidef (K : Ω → Matrix n n ℝ) {Θ : Matrix n n ℝ}
    (hInt : MatIntegrable μ (fun ω ↦ (K ω)ᵀ * Θ * K ω)) (hΘ : Θ.PosSemidef) :
    (expectMat μ (fun ω ↦ (K ω)ᵀ * Θ * K ω)).PosSemidef :=
  expectMat_posSemidef μ (fun ω ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using hΘ.conjTranspose_mul_mul_same (K ω)) hInt
private lemma frobInner_conjOp (K : Ω → Matrix n n ℝ) (A B : Matrix n n ℝ)
    (hB : MatIntegrable μ (fun ω ↦ K ω * B * (K ω)ᵀ))
    (hA : MatIntegrable μ (fun ω ↦ (K ω)ᵀ * A * K ω)) :
    frobInner A (expectMat μ (fun ω ↦ K ω * B * (K ω)ᵀ)) =
      frobInner (expectMat μ (fun ω ↦ (K ω)ᵀ * A * K ω)) B := by
  rw [expectMat_frobInner_right μ A hB, frobInner_comm _ B, expectMat_frobInner_right μ B hA]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp; rw [frobInner_comm B, frobInner_conj_eq])
private lemma expectMat_conj_eq_mean_add_centered [IsProbabilityMeasure μ] (K : Ω → Matrix n n ℝ)
    (A Θ : Matrix n n ℝ) (hK : MatIntegrable μ K) (hExp : expectMat μ K = A)
    (hProd : MatIntegrable μ (fun ω ↦ K ω * Θ * (K ω)ᵀ)) :
    expectMat μ (fun ω ↦ K ω * Θ * (K ω)ᵀ) =
      A * Θ * Aᵀ + expectMat μ (fun ω ↦ (K ω - A) * Θ * (K ω - A)ᵀ) := by
  have hKA : expectMat μ (fun ω ↦ K ω * Θ * Aᵀ) = A * Θ * Aᵀ := by
    rw [expectMat_mul_right μ (hK.mul_right Θ) Aᵀ, expectMat_mul_right μ hK Θ, hExp]
  have hAK : expectMat μ (fun ω ↦ A * Θ * (K ω)ᵀ) = A * Θ * Aᵀ := by
    rw [expectMat_mul_left μ (A * Θ) hK.transpose, ← expectMat_transpose, hExp]
  have h2 := (hK.mul_right Θ).mul_right Aᵀ; have h3 := hK.transpose.mul_left (A * Θ)
  have h4 : MatIntegrable μ (fun _ : Ω ↦ A * Θ * Aᵀ) := fun _ _ ↦ integrable_const _
  rw [show (fun ω ↦ (K ω - A) * Θ * (K ω - A)ᵀ) =
      fun ω ↦ ((K ω * Θ * (K ω)ᵀ - K ω * Θ * Aᵀ) - A * Θ * (K ω)ᵀ) + A * Θ * Aᵀ by
    funext ω; simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel,
    expectMat_add μ ((hProd.sub h2).sub h3) h4, expectMat_sub μ (hProd.sub h2) h3,
    expectMat_sub μ hProd h2, hKA, hAK, expectMat_const μ (A * Θ * Aᵀ)]; abel
end

private lemma op_mono_of_sub {f : BlockMat d → BlockMat d}
    (hSub : ∀ A B, f (A - B) = f A - f B) (hPsd : ∀ {Θ}, Θ.PosSemidef → (f Θ).PosSemidef)
    {A B : BlockMat d} (hAB : LoewnerLE A B) : LoewnerLE (f A) (f B) := by
  rw [loewnerLE_iff, ← hSub]; exact hPsd ((loewnerLE_iff _ _).mp hAB)

section
variable (H : Mat d) (α β : ℝ)
theorem opTil_iterate_eq (Θ : BlockMat d) (t : ℕ) :
    (opTil H α β)^[t] Θ = meanA α β H ^ t * Θ * (meanA α β H ^ t)ᵀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, opTil_def, pow_succ', Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
theorem opTilAdj_iterate_eq (Θ : BlockMat d) (t : ℕ) :
    (opTilAdj H α β)^[t] Θ = (meanA α β H ^ t)ᵀ * Θ * meanA α β H ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, opTilAdj_def, pow_succ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
@[simp] theorem opTil_zero : opTil H α β 0 = 0 := by rw [opTil_def]; simp
@[simp] theorem opTil_add (A B : BlockMat d) :
    opTil H α β (A + B) = opTil H α β A + opTil H α β B := by simp [opTil_def, mul_add, add_mul]
@[simp] theorem opTil_sub (A B : BlockMat d) :
    opTil H α β (A - B) = opTil H α β A - opTil H α β B := by simp [opTil_def, mul_sub, sub_mul]
@[simp] theorem opTil_smul (c : ℝ) (A : BlockMat d) : opTil H α β (c • A) = c • opTil H α β A := by
  simp [opTil_def]
theorem opTil_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    opTil H α β (∑ i ∈ s, f i) = ∑ i ∈ s, opTil H α β (f i) := by
  simp [opTil_def, Matrix.mul_sum, Matrix.sum_mul]
@[simp] theorem opTilAdj_zero : opTilAdj H α β 0 = 0 := by rw [opTilAdj_def]; simp
@[simp] theorem opTilAdj_add (A B : BlockMat d) :
    opTilAdj H α β (A + B) = opTilAdj H α β A + opTilAdj H α β B := by
  simp [opTilAdj_def, mul_add, add_mul]
@[simp] theorem opTilAdj_sub (A B : BlockMat d) :
    opTilAdj H α β (A - B) = opTilAdj H α β A - opTilAdj H α β B := by
  simp [opTilAdj_def, mul_sub, sub_mul]
@[simp] theorem opTilAdj_smul (c : ℝ) (A : BlockMat d) :
    opTilAdj H α β (c • A) = c • opTilAdj H α β A := by simp [opTilAdj_def]
theorem opTilAdj_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    opTilAdj H α β (∑ i ∈ s, f i) = ∑ i ∈ s, opTilAdj H α β (f i) := by
  simp [opTilAdj_def, Matrix.mul_sum, Matrix.sum_mul]
theorem opTil_isSymm {Θ : BlockMat d} (hΘ : Θ.IsSymm) : (opTil H α β Θ).IsSymm := by
  rw [opTil_def, IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
    hΘ.eq, Matrix.mul_assoc]
theorem opTilAdj_isSymm {Θ : BlockMat d} (hΘ : Θ.IsSymm) : (opTilAdj H α β Θ).IsSymm := by
  rw [opTilAdj_def, IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
    hΘ.eq, Matrix.mul_assoc]
/-- $\widetilde{\mathcal{T}}$ preserves positive semidefiniteness. -/
theorem opTil_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) : (opTil H α β Θ).PosSemidef := by
  rw [opTil_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using hΘ.mul_mul_conjTranspose_same (meanA α β H)
/-- $\widetilde{\mathcal{T}}^\top$ preserves positive semidefiniteness. -/
theorem opTilAdj_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) :
    (opTilAdj H α β Θ).PosSemidef := by
  rw [opTilAdj_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using hΘ.conjTranspose_mul_mul_same (meanA α β H)
theorem opTil_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (opTil H α β A) (opTil H α β B) := LoewnerLE.conj_mul_transpose hAB (meanA α β H)
theorem opTilAdj_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (opTilAdj H α β A) (opTilAdj H α β B) :=
  LoewnerLE.transpose_mul_conj hAB (meanA α β H)
theorem opTil_iterate_mono (t : ℕ) {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE ((opTil H α β)^[t] A) ((opTil H α β)^[t] B) := by
  rw [opTil_iterate_eq, opTil_iterate_eq]; exact LoewnerLE.conj_mul_transpose hAB (meanA α β H ^ t)
theorem opTilAdj_iterate_mono (t : ℕ) {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE ((opTilAdj H α β)^[t] A) ((opTilAdj H α β)^[t] B) := by
  rw [opTilAdj_iterate_eq, opTilAdj_iterate_eq]
  exact LoewnerLE.transpose_mul_conj hAB (meanA α β H ^ t)
/-- Adjointness of $\widetilde{\mathcal{T}}$ and $\widetilde{\mathcal{T}}^\top$. -/
theorem frobInner_opTil (A B : BlockMat d) :
    frobInner A (opTil H α β B) = frobInner (opTilAdj H α β A) B := by
  rw [opTil_def, opTilAdj_def, frobInner_conj_eq]
/-- Iterated adjointness $\langle A, \widetilde{\mathcal{T}}^t \circ B \rangle = \langle
(\widetilde{\mathcal{T}}^\top)^t \circ A, B \rangle$. -/
theorem frobInner_opTil_iterate (A B : BlockMat d) (t : ℕ) :
    frobInner A ((opTil H α β)^[t] B) = frobInner ((opTilAdj H α β)^[t] A) B := by
  rw [opTil_iterate_eq, opTilAdj_iterate_eq, frobInner_conj_eq]
end

section
variable (μ : Measure Ω) (a₀ : Ω → Vec d) (α β : ℝ)
@[simp] theorem opT_zero : opT μ a₀ α β 0 = 0 := by rw [opT_def]; simp
@[simp] theorem opM_zero : opM μ a₀ α β 0 = 0 := by rw [opM_def]; simp
@[simp] theorem opTAdj_zero : opTAdj μ a₀ α β 0 = 0 := by rw [opTAdj_def]; simp
@[simp] theorem opMAdj_zero : opMAdj μ a₀ α β 0 = 0 := by rw [opMAdj_def]; simp
@[simp] theorem opT_smul (c : ℝ) (A : BlockMat d) : opT μ a₀ α β (c • A) = c • opT μ a₀ α β A :=
  bilinOp_smul μ _ _ c A
@[simp] theorem opM_smul (c : ℝ) (A : BlockMat d) : opM μ a₀ α β (c • A) = c • opM μ a₀ α β A :=
  bilinOp_smul μ _ _ c A
@[simp] theorem opTAdj_smul (c : ℝ) (A : BlockMat d) :
    opTAdj μ a₀ α β (c • A) = c • opTAdj μ a₀ α β A := bilinOp_smul μ _ _ c A
@[simp] theorem opMAdj_smul (c : ℝ) (A : BlockMat d) :
    opMAdj μ a₀ α β (c • A) = c • opMAdj μ a₀ α β A := bilinOp_smul μ _ _ c A
theorem opT_isSymm {Θ : BlockMat d} (hΘ : Θ.IsSymm) : (opT μ a₀ α β Θ).IsSymm :=
  conjOp_isSymm μ _ hΘ
theorem opM_isSymm {Θ : BlockMat d} (hΘ : Θ.IsSymm) : (opM μ a₀ α β Θ).IsSymm :=
  conjOp_isSymm μ _ hΘ
theorem opTAdj_isSymm {Θ : BlockMat d} (hΘ : Θ.IsSymm) : (opTAdj μ a₀ α β Θ).IsSymm :=
  conjOpAdj_isSymm μ _ hΘ
theorem opMAdj_isSymm {Θ : BlockMat d} (hΘ : Θ.IsSymm) : (opMAdj μ a₀ α β Θ).IsSymm :=
  conjOpAdj_isSymm μ _ hΘ
end

section
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {a₀ : Ω → Vec d} (α β : ℝ)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
include hCov hFourth
theorem opT_add (A B : BlockMat d) : opT μ a₀ α β (A + B) = opT μ a₀ α β A + opT μ a₀ α β B :=
  bilinOp_add μ _ _ A B (matIntegrable_randJ_mul_transpose α β hCov hFourth A)
    (matIntegrable_randJ_mul_transpose α β hCov hFourth B)
theorem opT_sub (A B : BlockMat d) : opT μ a₀ α β (A - B) = opT μ a₀ α β A - opT μ a₀ α β B :=
  bilinOp_sub μ _ _ A B (matIntegrable_randJ_mul_transpose α β hCov hFourth A)
    (matIntegrable_randJ_mul_transpose α β hCov hFourth B)
theorem opT_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    opT μ a₀ α β (∑ i ∈ s, f i) = ∑ i ∈ s, opT μ a₀ α β (f i) :=
  bilinOp_sum μ _ _ s f fun i _ ↦ matIntegrable_randJ_mul_transpose α β hCov hFourth (f i)
theorem opM_add (A B : BlockMat d) : opM μ a₀ α β (A + B) = opM μ a₀ α β A + opM μ a₀ α β B :=
  bilinOp_add μ _ _ A B (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth A)
    (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth B)
theorem opM_sub (A B : BlockMat d) : opM μ a₀ α β (A - B) = opM μ a₀ α β A - opM μ a₀ α β B :=
  bilinOp_sub μ _ _ A B (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth A)
    (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth B)
theorem opM_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    opM μ a₀ α β (∑ i ∈ s, f i) = ∑ i ∈ s, opM μ a₀ α β (f i) :=
  bilinOp_sum μ _ _ s f fun i _ ↦ matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth (f i)
theorem opTAdj_add (A B : BlockMat d) :
    opTAdj μ a₀ α β (A + B) = opTAdj μ a₀ α β A + opTAdj μ a₀ α β B :=
  bilinOp_add μ _ _ A B (matIntegrable_randJ_transpose_mul α β hCov hFourth A)
    (matIntegrable_randJ_transpose_mul α β hCov hFourth B)
theorem opTAdj_sub (A B : BlockMat d) :
    opTAdj μ a₀ α β (A - B) = opTAdj μ a₀ α β A - opTAdj μ a₀ α β B :=
  bilinOp_sub μ _ _ A B (matIntegrable_randJ_transpose_mul α β hCov hFourth A)
    (matIntegrable_randJ_transpose_mul α β hCov hFourth B)
theorem opTAdj_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    opTAdj μ a₀ α β (∑ i ∈ s, f i) = ∑ i ∈ s, opTAdj μ a₀ α β (f i) :=
  bilinOp_sum μ _ _ s f fun i _ ↦ matIntegrable_randJ_transpose_mul α β hCov hFourth (f i)
theorem opMAdj_add (A B : BlockMat d) :
    opMAdj μ a₀ α β (A + B) = opMAdj μ a₀ α β A + opMAdj μ a₀ α β B :=
  bilinOp_add μ _ _ A B (matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth A)
    (matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth B)
theorem opMAdj_sub (A B : BlockMat d) :
    opMAdj μ a₀ α β (A - B) = opMAdj μ a₀ α β A - opMAdj μ a₀ α β B :=
  bilinOp_sub μ _ _ A B (matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth A)
    (matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth B)
theorem opMAdj_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    opMAdj μ a₀ α β (∑ i ∈ s, f i) = ∑ i ∈ s, opMAdj μ a₀ α β (f i) :=
  bilinOp_sum μ _ _ s f fun i _ ↦ matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth (f i)
/-- $\mathcal{T}$ preserves positive semidefiniteness. -/
theorem opT_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) : (opT μ a₀ α β Θ).PosSemidef :=
  conjOp_posSemidef μ _ (matIntegrable_randJ_mul_transpose α β hCov hFourth Θ) hΘ
/-- $\mathcal{M}$ preserves positive semidefiniteness. -/
theorem opM_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) : (opM μ a₀ α β Θ).PosSemidef :=
  conjOp_posSemidef μ _ (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth Θ) hΘ
/-- $\mathcal{T}^\top$ preserves positive semidefiniteness. -/
theorem opTAdj_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) : (opTAdj μ a₀ α β Θ).PosSemidef :=
  conjOpAdj_posSemidef μ _ (matIntegrable_randJ_transpose_mul α β hCov hFourth Θ) hΘ
/-- $\mathcal{M}^\top$ preserves positive semidefiniteness. -/
theorem opMAdj_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) : (opMAdj μ a₀ α β Θ).PosSemidef :=
  conjOpAdj_posSemidef μ _ (matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth Θ) hΘ
theorem opT_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (opT μ a₀ α β A) (opT μ a₀ α β B) :=
  op_mono_of_sub (opT_sub μ α β hCov hFourth) (opT_posSemidef μ α β hCov hFourth) hAB
theorem opM_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (opM μ a₀ α β A) (opM μ a₀ α β B) :=
  op_mono_of_sub (opM_sub μ α β hCov hFourth) (opM_posSemidef μ α β hCov hFourth) hAB
theorem opTAdj_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (opTAdj μ a₀ α β A) (opTAdj μ a₀ α β B) :=
  op_mono_of_sub (opTAdj_sub μ α β hCov hFourth) (opTAdj_posSemidef μ α β hCov hFourth) hAB
theorem opMAdj_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (opMAdj μ a₀ α β A) (opMAdj μ a₀ α β B) :=
  op_mono_of_sub (opMAdj_sub μ α β hCov hFourth) (opMAdj_posSemidef μ α β hCov hFourth) hAB
theorem opT_iterate_mono (t : ℕ) {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE ((opT μ a₀ α β)^[t] A) ((opT μ a₀ α β)^[t] B) := by
  induction t with
  | zero => exact hAB
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact opT_mono μ α β hCov hFourth ih

/-- Variance decomposition $\mathcal{T} = \widetilde{\mathcal{T}} + \mathcal{M}$. -/
theorem opT_eq_opTil_add_opM (Θ : BlockMat d) :
    opT μ a₀ α β Θ = opTil (covMatrix μ a₀) α β Θ + opM μ a₀ α β Θ :=
  expectMat_conj_eq_mean_add_centered μ (fun ω ↦ randJ α β (a₀ ω))
    (meanA α β (covMatrix μ a₀)) Θ (matIntegrable_randJ α β hCov)
    (expectMat_randJ μ a₀ α β hCov) (matIntegrable_randJ_mul_transpose α β hCov hFourth Θ)

/-- Adjoint variance decomposition $\mathcal{T}^\top = \widetilde{\mathcal{T}}^\top +
\mathcal{M}^\top$. -/
theorem opTAdj_eq_opTilAdj_add_opMAdj (Θ : BlockMat d) :
    opTAdj μ a₀ α β Θ = opTilAdj (covMatrix μ a₀) α β Θ + opMAdj μ a₀ α β Θ := by
  rw [opTAdj_def, opTilAdj_def, opMAdj_def]
  have h := expectMat_conj_eq_mean_add_centered μ (fun ω ↦ (randJ α β (a₀ ω))ᵀ)
    (meanA α β (covMatrix μ a₀))ᵀ Θ (matIntegrable_randJ α β hCov).transpose
    (by rw [← expectMat_transpose, expectMat_randJ μ a₀ α β hCov])
    (by simpa using matIntegrable_randJ_transpose_mul α β hCov hFourth Θ)
  simpa [← Matrix.transpose_sub, Matrix.transpose_transpose] using h

/-- Adjointness of $\mathcal{T}$ and $\mathcal{T}^\top$. -/
theorem frobInner_opT (A B : BlockMat d) :
    frobInner A (opT μ a₀ α β B) = frobInner (opTAdj μ a₀ α β A) B :=
  frobInner_conjOp μ _ A B (matIntegrable_randJ_mul_transpose α β hCov hFourth B)
    (matIntegrable_randJ_transpose_mul α β hCov hFourth A)
/-- Adjointness of $\mathcal{M}$ and $\mathcal{M}^\top$. -/
theorem frobInner_opM (A B : BlockMat d) :
    frobInner A (opM μ a₀ α β B) = frobInner (opMAdj μ a₀ α β A) B :=
  frobInner_conjOp μ _ A B (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth B)
    (matIntegrable_randJ_sub_meanA_transpose_mul α β hCov hFourth A)
/-- Iterated adjointness $\langle A, \mathcal{T}^t \circ B \rangle = \langle (\mathcal{T}^\top)^t
\circ A, B \rangle$. -/
theorem frobInner_opT_iterate (A B : BlockMat d) (t : ℕ) :
    frobInner A ((opT μ a₀ α β)^[t] B) = frobInner ((opTAdj μ a₀ α β)^[t] A) B := by
  induction t generalizing A B with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      frobInner_opT μ α β hCov hFourth, ih]
end
end

/-- Mini-batch transition matrix $\mathcal{J}^{mb} = \frac{1}{m} \sum_{k=1}^m \mathcal{J}_k$. -/
def randJMinibatch (α β : ℝ) {m : ℕ} (a : Fin m → Vec d) : BlockMat d :=
  (1 / (m : ℝ)) • ∑ k : Fin m, randJ α β (a k)
theorem randJMinibatch_def (α β : ℝ) {m : ℕ} (a : Fin m → Vec d) :
    randJMinibatch α β a = (1 / (m : ℝ)) • ∑ k : Fin m, randJ α β (a k) := by rfl

section
variable {m : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') (a : Fin m → Ω' → Vec d)
/-- Mini-batch second-moment operator $\mathcal{T}_{mb} \circ \Theta$. -/
def opTMinibatch (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat P (fun ω ↦
    randJMinibatch α β (fun k ↦ a k ω) * Θ * (randJMinibatch α β (fun k ↦ a k ω))ᵀ)
theorem opTMinibatch_def (α β : ℝ) (Θ : BlockMat d) :
    opTMinibatch P a α β Θ = expectMat P (fun ω ↦ randJMinibatch α β (fun k ↦ a k ω) * Θ *
      (randJMinibatch α β (fun k ↦ a k ω))ᵀ) := by rfl
/-- Mini-batch multiplicative noise operator $\mathcal{M}_{mb} \circ \Theta$. -/
def opMMinibatch (H : Mat d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat P (fun ω ↦ (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H) * Θ *
    (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H)ᵀ)
theorem opMMinibatch_def (H : Mat d) (α β : ℝ) (Θ : BlockMat d) :
    opMMinibatch P a H α β Θ = expectMat P (fun ω ↦
      (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H) * Θ *
        (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H)ᵀ) := by rfl
/-- Adjoint mini-batch multiplicative noise operator $\mathcal{M}_{mb}^\top \circ \Theta$. -/
def opMMinibatchAdj (H : Mat d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  expectMat P (fun ω ↦ (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H)ᵀ * Θ *
    (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H))
theorem opMMinibatchAdj_def (H : Mat d) (α β : ℝ) (Θ : BlockMat d) :
    opMMinibatchAdj P a H α β Θ = expectMat P (fun ω ↦
      (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H)ᵀ * Θ *
        (randJMinibatch α β (fun k ↦ a k ω) - meanA α β H)) := by rfl
end

private lemma continuous_randJ_entry (α β : ℝ) (i j : BlockIdx d) :
    Continuous (fun x : Vec d ↦ randJ α β x i j) := by
  have hCoord : ∀ r : Fin d, Continuous (fun x : Vec d ↦ x r) := fun r ↦
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r
  simp_rw [randJ_def]; rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, outer_apply] <;> fun_prop

private lemma randJMinibatch_sub_meanA {m : ℕ} (hm0 : (m : ℝ) ≠ 0) (α β : ℝ)
    (a : Fin m → Vec d) (A : BlockMat d) :
    randJMinibatch α β a - A = (1 / (m : ℝ)) • ∑ k : Fin m, (randJ α β (a k) - A) := by
  rw [randJMinibatch_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
    one_div_mul_cancel hm0, one_smul]

section
variable {m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (P : Measure Ω') (μ : Measure Ω) [IsProbabilityMeasure μ]
  (hm : 0 < m) (a : Fin m → Ω' → Vec d) (a₀ : Ω → Vec d) (α β : ℝ)
include hm

private lemma opMMinibatch_kernel_eq (hIndep : ProbabilityTheory.iIndepFun a P)
    (hIdent : ∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (Θ : BlockMat d) (useTrans : Bool) :
    let A := meanA α β (covMatrix μ a₀)
    let kern : Vec d → BlockMat d :=
      fun x ↦ if useTrans then (randJ α β x - A)ᵀ else randJ α β x - A
    expectMat P (fun ω ↦ ((1 / (m : ℝ)) • ∑ k : Fin m, kern (a k ω)) * Θ *
        ((1 / (m : ℝ)) • ∑ k : Fin m, kern (a k ω))ᵀ) =
      (1 / (m : ℝ)) • expectMat μ (fun ω ↦ kern (a₀ ω) * Θ * (kern (a₀ ω))ᵀ) := by
  intro A kern; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hCK : ∀ i j : BlockIdx d, Continuous (fun x : Vec d ↦ kern x i j) := fun i j ↦ by
    cases useTrans <;> exact (continuous_randJ_entry α β _ _).sub continuous_const
  have hKI : ∀ k i p, Integrable (fun ω ↦ kern (a k ω) i p) P := fun k i p ↦
    ((hIdent k).comp (hCK i p).measurable).symm.integrable_snd
      (by cases useTrans <;> exact (matIntegrable_randJ α β hCov _ _).sub (integrable_const _))
  have hOffE : ∀ {k l : Fin m}, k ≠ l → ∀ i p q j : BlockIdx d,
      Integrable (fun ω ↦ kern (a k ω) i p * kern (a l ω) j q) P := fun hkl i p q j ↦
    ((hIndep.indepFun hkl).comp (hCK i p).measurable (hCK j q).measurable).integrable_mul
      (hKI _ i p) (hKI _ j q)
  have hPair : ∀ k l : Fin m, MatIntegrable P (fun ω ↦ kern (a k ω) * Θ * (kern (a l ω))ᵀ) :=
    fun k l ↦ matIntegrable_mul_const_mul Θ fun i p q j ↦ by
      by_cases hkl : k = l
      · subst hkl
        refine ((hIdent k).comp ((hCK i p).mul (hCK j q)).measurable).symm.integrable_snd ?_
        cases useTrans <;> exact integrable_randJ_sub_entry_mul α β A A hCov hFourth _ _ _ _
      · exact hOffE hkl i p q j
  rw [show (fun ω ↦ ((1 / (m : ℝ)) • ∑ k : Fin m, kern (a k ω)) * Θ *
        ((1 / (m : ℝ)) • ∑ k : Fin m, kern (a k ω))ᵀ) = fun ω ↦ (1 / (m : ℝ)) ^ 2 •
        ∑ k : Fin m, ∑ l : Fin m, kern (a k ω) * Θ * (kern (a l ω))ᵀ by
      funext ω; simp only [Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; simp [sq],
    expectMat_smul, expectMat_sum P Finset.univ _ fun k _ i j ↦
      by simpa only [Matrix.sum_apply] using integrable_finsetSum _ fun l _ ↦ hPair k l i j]
  simp_rw [expectMat_sum P Finset.univ _ fun l _ ↦ hPair _ l]
  have hExp0 : expectMat μ (fun ω ↦ kern (a₀ ω)) = 0 := by
    have hC : MatIntegrable μ (fun _ : Ω ↦ A) := fun _ _ ↦ integrable_const _
    have h0 : expectMat μ (fun ω ↦ randJ α β (a₀ ω) - A) = 0 := by
      rw [expectMat_sub μ (matIntegrable_randJ α β hCov) hC,
        expectMat_randJ μ a₀ α β hCov, expectMat_const μ A, sub_self]
    cases useTrans
    · exact h0
    · exact (expectMat_transpose μ _).symm.trans (by rw [h0, transpose_zero])
  have hZeroK : ∀ k i q, ∫ ω, kern (a k ω) i q ∂P = 0 := fun k i q ↦ by
    have hId := ((hIdent k).comp (hCK i q).measurable).integral_eq
    dsimp only [Function.comp_def] at hId
    rw [hId]; simpa [expectMat_apply] using congr_fun (congr_fun hExp0 i) q
  have hDiag : ∀ k : Fin m, expectMat P (fun ω ↦ kern (a k ω) * Θ * (kern (a k ω))ᵀ) =
      expectMat μ (fun ω ↦ kern (a₀ ω) * Θ * (kern (a₀ ω))ᵀ) := fun k ↦
    Matrix.ext fun i j ↦ ((hIdent k).comp (show Continuous
      (fun x : Vec d ↦ (kern x * Θ * (kern x)ᵀ) i j) by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact continuous_finsetSum _ fun q _ ↦ (continuous_finsetSum _ fun p _ ↦
          (hCK i p).mul continuous_const).mul (hCK j q)).measurable).integral_eq
  have hOff : ∀ k l : Fin m, k ≠ l →
      expectMat P (fun ω ↦ kern (a k ω) * Θ * (kern (a l ω))ᵀ) = 0 := fun k l hkl ↦
    Matrix.ext fun i j ↦ by
      simp only [expectMat_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Finset.mul_sum, mul_assoc]
      simp_rw [mul_left_comm (kern (a k _) i _) (Θ _ _) (kern (a l _) j _)]
      have hT : ∀ q p, Integrable (fun ω ↦ Θ q p * (kern (a k ω) i q * kern (a l ω) j p)) P :=
        fun q p ↦ (hOffE hkl i q p j).const_mul (Θ q p)
      rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun p _ ↦ hT q p]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [integral_finsetSum _ fun p _ ↦ hT q p]
      refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [integral_const_mul]
      have hP := ((hIndep.indepFun hkl).comp (hCK i q).measurable
        (hCK j p).measurable).integral_fun_mul_eq_mul_integral
        ((hCK i q).measurable.comp_aemeasurable (hIdent k).aemeasurable_fst).aestronglyMeasurable
        ((hCK j p).measurable.comp_aemeasurable (hIdent l).aemeasurable_fst).aestronglyMeasurable
      dsimp only [Function.comp_def] at hP; rw [hP, hZeroK k i q, zero_mul, mul_zero]
  simp_rw [fun k : Fin m ↦ show ∑ l : Fin m, expectMat P (fun ω ↦ kern (a k ω) * Θ *
      (kern (a l ω))ᵀ) = expectMat μ (fun ω ↦ kern (a₀ ω) * Θ * (kern (a₀ ω))ᵀ) by
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ hOff k l hlk.symm) (by simp), hDiag k]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; field_simp [hm0]

/-- Mini-batch multiplicative noise scaling $\mathcal{M}_{mb} = \frac{1}{m} \mathcal{M}$. -/
theorem opMMinibatch_eq_smul_opM (hIndep : ProbabilityTheory.iIndepFun a P)
    (hIdent : ∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) (Θ : BlockMat d) :
    opMMinibatch P a (covMatrix μ a₀) α β Θ = (1 / (m : ℝ)) • opM μ a₀ α β Θ := by
  rw [opMMinibatch_def, opM_def]; simp_rw [randJMinibatch_sub_meanA (Nat.cast_ne_zero.mpr hm.ne')]
  simpa using opMMinibatch_kernel_eq P μ hm a a₀ α β hIndep hIdent hCov hFourth Θ false

/-- Adjoint mini-batch scaling $\mathcal{M}_{mb}^\top = \frac{1}{m} \mathcal{M}^\top$. -/
theorem opMMinibatchAdj_eq_smul_opMAdj (hIndep : ProbabilityTheory.iIndepFun a P)
    (hIdent : ∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) (Θ : BlockMat d) :
    opMMinibatchAdj P a (covMatrix μ a₀) α β Θ = (1 / (m : ℝ)) • opMAdj μ a₀ α β Θ := by
  have hK := opMMinibatch_kernel_eq P μ hm a a₀ α β hIndep hIdent hCov hFourth Θ true
  dsimp only at hK
  simp only [↓reduceIte, Matrix.transpose_smul, Matrix.transpose_sum,
    Matrix.transpose_transpose] at hK
  rw [opMMinibatchAdj_def, opMAdj_def]
  simp_rw [randJMinibatch_sub_meanA (Nat.cast_ne_zero.mpr hm.ne'), Matrix.transpose_smul,
    Matrix.transpose_sum]; exact hK

/-- Mini-batch variance decomposition $\mathcal{T}_{mb} = \widetilde{\mathcal{T}} +
\mathcal{M}_{mb}$. -/
theorem opTMinibatch_eq_opTil_add_opMMinibatch [IsProbabilityMeasure P]
    (hIdent : ∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) (Θ : BlockMat d) :
    opTMinibatch P a α β Θ =
      opTil (covMatrix μ a₀) α β Θ + opMMinibatch P a (covMatrix μ a₀) α β Θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let A := meanA α β (covMatrix μ a₀); let J := fun ω ↦ randJMinibatch α β (fun k ↦ a k ω)
  have hRInt : ∀ k : Fin m, MatIntegrable P (fun ω ↦ randJ α β (a k ω)) := fun k i j ↦
    ((hIdent k).comp (continuous_randJ_entry α β i j).measurable).symm.integrable_snd
      (matIntegrable_randJ α β hCov i j)
  have hMbInt : MatIntegrable P J := fun i j ↦ by
    simp only [J, randJMinibatch_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun k _ ↦ hRInt k i j).const_mul _
  have hExpMb : expectMat P J = A := by
    simp_rw [J, randJMinibatch_def]
    rw [expectMat_smul, expectMat_sum P Finset.univ _ fun k _ ↦ hRInt k]
    simp_rw [fun k : Fin m ↦ show expectMat P (fun ω ↦ randJ α β (a k ω)) = A from
      Matrix.ext fun i j ↦ by
        have hId := ((hIdent k).comp (continuous_randJ_entry α β i j).measurable).integral_eq
        dsimp only [Function.comp_def] at hId
        rw [expectMat_apply, hId]; exact congr_fun (congr_fun (expectMat_randJ μ a₀ α β hCov) i) j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel hm0, one_smul]
  have hSq : ∀ (k : Fin m) (i j : BlockIdx d), Integrable (fun ω ↦ randJ α β (a k ω) i j ^ 2) P :=
    fun k i j ↦
      ((hIdent k).comp ((continuous_randJ_entry α β i j).pow 2).measurable).symm.integrable_snd
        (by simpa [Function.comp_def, sq] using
          integrable_randJ_sub_entry_mul α β 0 0 hCov hFourth i j i j)
  have hProdInt : MatIntegrable P (fun ω ↦ J ω * Θ * (J ω)ᵀ) :=
    matIntegrable_mul_const_mul Θ fun i p q j ↦ by
      rw [show (fun ω ↦ J ω i p * (J ω)ᵀ q j) = fun ω ↦ (1 / (m : ℝ)) ^ 2 *
            ∑ k : Fin m, ∑ l : Fin m, randJ α β (a k ω) i p * randJ α β (a l ω) j q by
        ext ω; simp only [J, randJMinibatch_def, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring]
      refine (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ?_).const_mul _
      have hAM : AEStronglyMeasurable (fun ω ↦ randJ α β (a k ω) i p * randJ α β (a l ω) j q) P :=
        (((continuous_randJ_entry α β i p).measurable.comp_aemeasurable
          (hIdent k).aemeasurable_fst).mul
          ((continuous_randJ_entry α β j q).measurable.comp_aemeasurable
            (hIdent l).aemeasurable_fst)).aestronglyMeasurable
      refine (((hSq k i p).add (hSq l j q)).div_const 2).mono' hAM
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_abs (randJ α β (a k ω) i p), sq_abs (randJ α β (a l ω) j q),
        sq_nonneg (|randJ α β (a k ω) i p| - |randJ α β (a l ω) j q|)]
  rw [opTMinibatch_def, opTil_def, opMMinibatch_def]
  exact expectMat_conj_eq_mean_add_centered P J A Θ hMbInt hExpMb hProdInt
end

/-! ### Nesterov Potentials (Appendix C.5: Lemma 27 & Lemma 28) -/

/-- Deterministic Nesterov quadratic potential bound for
$\widetilde{\mathcal{T}}^t \circ (\theta_0 \otimes \theta_0)$ with
$\theta_0 = \begin{bmatrix} 0 \\ x_0 - x_* \end{bmatrix}$. -/
theorem nesterovPotential_H {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hL : LoewnerLE (β • H) 1) (x₀ xStar : Vec d) (t : ℕ) :
    frobInner (upsilonMat H)
        ((opTil H α β)^[t] (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)))) ≤
      min (1 / α) (8 * (t + 1 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let z := x₀ - xStar; let G := fun i ↦ gammaMat (α * lam i) (β * lam i) ^ t
  have hOuter : outerBlock (toBlockVec 0 z) (toBlockVec 0 z) = kron2 (invA2Mat 1) (outer z z) := by
    ext (i | i) (j | j) <;> simp [kron2_def, outerBlock_apply, outer_apply, toBlockVec_def]
  have hConj : (meanA α β H ^ t)ᵀ * upsilonMat H * meanA α β H ^ t =
      ∑ i : Fin d, kron2 ((G i)ᵀ * (lam i • onesMat2) * G i) (outer (e i) (e i)) := by
    rw [meanA_pow_eq_sum_kron2 α β hH.isHermitian t, upsilonMat_eq_sum_kron2 hH.isHermitian,
      transpose_sum]; simp_rw [kron2_transpose, outer_transpose]
    rw [sum_kron2_mul_sum_kron2, sum_kron2_mul_sum_kron2]
  rw [opTil_iterate_eq, frobInner_conj_eq, hConj, hOuter, frobInner_sum_left]
  calc ∑ i : Fin d, frobInner (kron2 ((G i)ᵀ * (lam i • onesMat2) * G i) (outer (e i) (e i)))
        (kron2 (invA2Mat 1) (outer z z))
      ≤ ∑ i : Fin d, min (1 / α) (8 * (t + 1 : ℝ) / β) * ⟪e i, z⟫ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hLP : 0 < lam i := posDef_eigenvalues_pos hH i
          have hM := mul_le_mul_of_nonneg_left (sq_add_gammaMat_pow_mulVec_le_min
            (mul_pos hα hLP) (mul_le_mul_of_nonneg_right hαβ hLP.le)
            (smul_eigenvalue_le_of_loewnerLE_smul_one hH (by simpa using hL) i) t) hLP.le
          rw [mul_min_of_nonneg _ _ hLP.le,
            show lam i * (1 / (α * lam i)) = 1 / α by field_simp [hLP.ne'],
            show lam i * (8 * (t + 1 : ℝ) / (β * lam i)) = 8 * (t + 1 : ℝ) / β by
              field_simp [hLP.ne']] at hM
          have hF : frobInner2 ((G i)ᵀ * (lam i • onesMat2) * G i) (invA2Mat 1) =
              lam i * ((G i).mulVec ![0, 1] 0 + (G i).mulVec ![0, 1] 1) ^ 2 := by
            rw [frobInner2_def, ← trace_transpose, Matrix.transpose_mul, transpose_transpose,
              ← frobInner2_def, frobInner2_invA2Mat]
            simp only [one_pow, div_one, one_mul, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.smul_apply, smul_eq_mul, onesMat2_apply, Fin.sum_univ_two, Fin.isValue,
              Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          rw [frobInner_kron2, hF, frobInner_outer_self, quadForm_outer_self, real_inner_comm]
          exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    _ = min (1 / α) (8 * (t + 1 : ℝ) / β) * ‖z‖ ^ 2 := by
        rw [← Finset.mul_sum, e.sum_sq_inner_right z]

/-- Repaired Nesterov inverse quadratic potential bound: for $(\alpha + 2\beta)H \preccurlyeq I$
and $0 < \alpha \le \beta$, $\langle \mathrm{diag}(0, \alpha^{-2} H^{-1}),
\widetilde{\mathcal{T}}^t \circ \Xi \rangle \le 2 d$. -/
theorem nesterovPotential_H_inverse {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (t : ℕ) :
    frobInner (invAlpha2HInv α H) ((opTil H α β)^[t] (xiMat α β H)) ≤ 2 * (d : ℝ) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let G := fun i ↦ gammaMat (α * lam i) (β * lam i) ^ t
  have hOp : (opTil H α β)^[t] (xiMat α β H) =
      ∑ i : Fin d, kron2 (G i * (lam i • alephMat α β) * (G i)ᵀ) (outer (e i) (e i)) := by
    rw [opTil_iterate_eq, meanA_pow_eq_sum_kron2 α β hH.isHermitian t,
      xiMat_eq_sum_kron2 α β hH.isHermitian, transpose_sum]
    simp_rw [kron2_transpose, outer_transpose]
    rw [sum_kron2_mul_sum_kron2, sum_kron2_mul_sum_kron2]
  rw [hOp, invAlpha2HInv_eq_sum_kron2 α hH, frobInner_sum_kron2]
  calc ∑ i : Fin d, frobInner2 ((lam i)⁻¹ • invA2Mat α) (G i * (lam i • alephMat α β) * (G i)ᵀ)
      ≤ ∑ _ : Fin d, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hLP : 0 < lam i := posDef_eigenvalues_pos hH i
        have hS : (α + 2 * β) * lam i ≤ 1 := by
          simpa using smul_eigenvalue_le_of_loewnerLE_smul_one hH (by simpa using hL) i
        have hEqF :
            frobInner2 ((lam i)⁻¹ • invA2Mat α) (G i * (lam i • alephMat α β) * (G i)ᵀ) =
              frobInner2 (invA2Mat (α * lam i))
                (G i * alephMat (α * lam i) (β * lam i) * (G i)ᵀ) := by
          have hAl : alephMat (α * lam i) (β * lam i) = (lam i) ^ 2 • alephMat α β := by
            ext r c; fin_cases r <;> fin_cases c <;> simp [alephMat_def] <;> ring
          rw [frobInner2_invA2Mat, frobInner2_def, hAl]
          simp only [trace, diag_apply, Fin.sum_univ_two, Fin.isValue, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, invA2Mat_apply_zero_zero,
            invA2Mat_apply_zero_one, invA2Mat_apply_one_zero, invA2Mat_apply_one_one]
          field_simp [hLP.ne']; ring
        have hFr : α * lam i / (1 - β * lam i) ^ 2 ≤ 1 :=
          (div_le_one (sq_pos_of_pos (by nlinarith))).mpr (by nlinarith [sq_nonneg (β * lam i)])
        linarith [hEqF, frobInner2_invA2Mat_gammaMat_pow_le (mul_pos hα hLP)
          (mul_le_mul_of_nonneg_right hαβ hLP.le) (by nlinarith : β * lam i < 1) t]
    _ = 2 * (d : ℝ) := by simp [mul_comm]

/-- Counterexample refuting the unscaled upper bound $\le 2$ (without dimension factor $d$) under
all standing assumptions of Theorem 1 and Lemma 28, via the uniform one-hot distribution on
$\mathbb{R}^3$ ($d = 3$, $\mathbf{H} = \frac{1}{3} I_3$, $R = 1$, $\tilde{\kappa} = 3$,
$\sigma = 0$, $\alpha = 1/24$, $\beta = 1/4$, $t = 0$; exact value $3 > 2$). -/
theorem errata_nesterovPotential_H_inverse_counterexample :
    let μ : Measure (Fin 3) := (1 / 3 : ENNReal) • Measure.count
    let a₀ : Fin 3 → Vec 3 := fun i ↦ EuclideanSpace.single i 1
    let b₀ : Fin 3 → ℝ := fun _ ↦ 0
    let xStar : Vec 3 := 0
    let α : ℝ := 1 / 24
    let β : ℝ := 1 / 4
    let R : ℝ := 1
    let κTil : ℝ := 3
    let σ : ℝ := 0
    IsProbabilityMeasure μ ∧ (covMatrix μ a₀).PosDef ∧
      MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ
        (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      Integrable (fun ω ↦ (b₀ ω) ^ 2) μ ∧
      (∀ x : Vec 3, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x) ∧
      HasFourthMoment μ a₀ R ∧ HasNoiseCovariance μ a₀ b₀ xStar σ ∧
      HasStatConditionNumber μ a₀ κTil ∧
      0 < α ∧ 0 < β ∧ α ≤ β / 2 ∧
      (α + 2 * β) * R ^ 2 ≤ 1 ∧ α ≤ β / (2 * κTil) ∧
      LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1 ∧
      2 < frobInner (invAlpha2HInv α (covMatrix μ a₀))
        ((opTil (covMatrix μ a₀) α β)^[0] (xiMat α β (covMatrix μ a₀))) := by
  intro μ a₀ b₀ xStar α β R κTil σ
  have hProb : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat]
    rw [one_div]; exact ENNReal.inv_mul_cancel (a := (3 : ENNReal)) (by norm_num) (by norm_num)⟩
  have hIntFin : ∀ f : Fin 3 → ℝ, ∫ x, f x ∂μ = (1 / 3 : ℝ) * ∑ x : Fin 3, f x := fun f ↦ by
    rw [show μ = (1 / 3 : ENNReal) • Measure.count from rfl, integral_smul_measure,
      MeasureTheory.integral_count]; simp [ENNReal.toReal_inv]
  have hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) := fun _ _ ↦ Integrable.of_finite
  have hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) :=
    fun _ _ ↦ Integrable.of_finite
  have hNoiseInt :
      MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) :=
    fun _ _ ↦ Integrable.of_finite
  have hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ := Integrable.of_finite
  have hH : covMatrix μ a₀ = (1 / 3 : ℝ) • (1 : Mat 3) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [covMatrix_apply, hIntFin, a₀, PiLp.single_apply]
  have hPos : (covMatrix μ a₀).PosDef := by
    rw [hH]; exact (PosDef.one : (1 : Mat 3).PosDef).smul (by norm_num)
  have hMin : ∀ x : Vec 3, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x := fun x ↦ by
    have hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 := by
      ext i; simp [expectVec_apply, noiseEta_def, xStar, b₀]
    exact popRisk_le_popRisk μ a₀ b₀ x xStar hOpt hCov (fun _ ↦ Integrable.of_finite)
      Integrable.of_finite
  have hFourthM : HasFourthMoment μ a₀ R := by
    refine hasFourthMoment_of_norm_sq_le μ a₀ R (fun ω ↦ ?_) hCov hFourth
    simp [a₀, R]
  have hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ := by
    rw [hasNoiseCovariance_iff]
    have hZ : (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) =
        fun _ ↦ 0 := by ext ω i j; simp [noiseEta_def, xStar, b₀]
    rw [hZ, expectMat_zero, show σ ^ 2 • covMatrix μ a₀ = 0 by simp [σ]]
  have hStat : HasStatConditionNumber μ a₀ κTil := by
    rw [hasStatConditionNumber_iff, hH]
    have hInv : ((1 / 3 : ℝ) • (1 : Mat 3))⁻¹ = (3 : ℝ) • (1 : Mat 3) := by
      refine inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, one_mul]; norm_num
    have hQuad : ∀ ω : Fin 3, quadForm ((1 / 3 : ℝ) • (1 : Mat 3))⁻¹ (a₀ ω) = κTil := fun ω ↦ by
      rw [hInv, quadForm_def, matVec_smul_left, matVec_one, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp [a₀, κTil]
    simp_rw [hQuad]
    rw [expectMat_smul, ← covMatrix_def, hH]
  refine ⟨hProb, hPos, hCov, hFourth, hNoiseInt, hBSq, hMin, hFourthM, hNoise, hStat,
    by norm_num [α], by norm_num [β], by norm_num [α, β], by norm_num [α, β, R],
    by norm_num [α, β, κTil], ?_, ?_⟩
  · rw [loewnerLE_iff, hH, smul_smul,
      show (1 : Mat 3) - ((α + 2 * β) * (1 / 3)) • (1 : Mat 3) = (59 / 72 : ℝ) • (1 : Mat 3) by
        dsimp only [α, β]; nth_rw 1 [← one_smul ℝ (1 : Mat 3)]; rw [← sub_smul]; norm_num]
    exact PosSemidef.one.smul (by norm_num)
  · simp only [Function.iterate_zero, id_eq]
    rw [frobInner_invAlpha2HInv_xiMat β (by norm_num [α]) hPos]; norm_num

end Papers.arxiv_2203_01744
end
