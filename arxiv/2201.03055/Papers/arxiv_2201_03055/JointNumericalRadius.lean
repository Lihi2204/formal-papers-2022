module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla,
   "Subdifferential set of the joint numerical radius of a tuple of matrices", arXiv:2201.03055v2,
   https://arxiv.org/abs/2201.03055, DOI: https://doi.org/10.1080/03081087.2022.2119194.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03055.Basic
public import Papers.arxiv_2201_03055.SubdifferentialCalculus

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.Extreme

/-!
# Subdifferential of the Joint Numerical Radius and Applications

Formalization of the main results of Priyanka Grover and Sushil Singla,
*Subdifferential set of the joint numerical radius of a tuple of matrices* (`arXiv:2201.03055v2`,
`Subdifferential_of_the_joint_numerical_radius.tex`):

1. **Active unit-vector set and subgradient atoms**:
   `Papers.arxiv_2201_03055.jointNumericalRadiusActiveSet` (compactness and nonemptiness) and
   `Papers.arxiv_2201_03055.jointNumericalRadiusSubgradAtom` (with trace inner-product formula).
2. **Theorem 1.1**:
   - Part (i) (`Papers.arxiv_2201_03055.tupleSubdifferential_jointNumericalRadius_eq_convexHull`):
     exact convex-hull characterization of `∂ω(A)` for `A ≠ 0` via the Baklouti–Feki double-sphere
     supremum, the compact Danskin subdifferential theorem, the affine chain rule, and
     Cauchy–Schwarz equality.
   - Part (ii) (`Papers.arxiv_2201_03055.tendsto_rightSlope_jointNumericalRadius_eq_sSup`):
     right-hand directional derivative limit `lim_{t → 0⁺} (ω(A + t B) - ω(A)) / t` and its
     attainment over `jointNumericalRadiusActiveSet A`.
3. **Theorem 1.2** (`Papers.arxiv_2201_03055.isJointNumericalRadiusOrthogonal_iff`):
   characterization of Birkhoff–James orthogonality `A ⊥_{ω} B` in `(M_n(ℂ)^d, ω)`.
4. **Theorem 1.3**
   (`Papers.arxiv_2201_03055.forall_jointNumericalRadius_add_tupleScalarMul_ge_iff`):
   characterization of `ω(A + λ B) ≥ ω(A)` for all `λ ∈ ℂ^d` via convex combinations over the active
   set.
5. **Remark 2** (`Papers.arxiv_2201_03055.isJointNumericalRadiusParallel_iff`):
   characterization of norm parallelism `ω(A + λ B) = ω(A) + ω(B)` (`|λ| = 1`) in `(M_n(ℂ)^d, ω)`.
6. **Directional-derivative sanity check and nontrivial witness**:
   `Papers.arxiv_2201_03055.eq_one_one_right_deriv_rhs_counterexample` (confirming that eq. (1.1)
   genuinely requires the direction matrix `B` rather than the base point `A`) and a
   non-degenerate `2 × 2` two-matrix witness
   (`Papers.arxiv_2201_03055.exists_nontrivial_jointNumericalRadiusOrthogonal`).

## Source correspondence

- `Subdifferential_of_the_joint_numerical_radius.tex`: Section 1 (eq. (1.1), Theorem 1.1(i)–(ii)
  `\label{main}`, Theorem 1.2 `\label{100000}`, Theorem 1.3 `\label{101010}`), Section 2 (Proofs of
  Theorem 1.1, Theorem 1.2, and Theorem 1.3), and Section 3 (Remark 2).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise ComplexConjugate

namespace Papers.arxiv_2201_03055

/-! ### Active Unit Vectors, Subgradient Atoms, and Euclidean Identification -/

section ActiveSetAndAtoms

/-- The set of active unit vectors `x ∈ ℂⁿ` attaining `jointNumericalRadius A`:
`‖x‖ = 1` and `(∑ k, ‖⟪x, A_k x⟫_ℂ‖²)^{1/2} = jointNumericalRadius A`. -/
@[expose]
def jointNumericalRadiusActiveSet {n d : ℕ} (A : MatrixTuple n d) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {x : EuclideanSpace ℂ (Fin n) | ‖x‖ = 1 ∧
    Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) = jointNumericalRadius A}

/-- Unfolding lemma for `jointNumericalRadiusActiveSet`. -/
theorem jointNumericalRadiusActiveSet_def {n d : ℕ} (A : MatrixTuple n d) :
    jointNumericalRadiusActiveSet A =
      {x : EuclideanSpace ℂ (Fin n) | ‖x‖ = 1 ∧
        Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) = jointNumericalRadius A} :=
  rfl

/-- Membership characterization for `jointNumericalRadiusActiveSet`. -/
@[simp]
theorem mem_jointNumericalRadiusActiveSet_iff {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ jointNumericalRadiusActiveSet A ↔
      ‖x‖ = 1 ∧
        Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) = jointNumericalRadius A :=
  Iff.rfl

private lemma continuous_sqrt_sum_norm_inner_sq {n d : ℕ} (A : MatrixTuple n d) :
    Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
      Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2)) := by
  have hsum_cont : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
      ∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
    classical
    refine Finset.univ.induction_on continuous_const fun k s hk ih ↦ ?_
    simp only [Finset.sum_insert hk]
    have hlin : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ (A k).toEuclideanLin x) :=
      LinearMap.continuous_of_finiteDimensional (A k).toEuclideanLin
    exact (((continuous_id.inner hlin).norm).pow 2).add ih
  exact Real.continuous_sqrt.comp hsum_cont

/-- The active unit-vector set `jointNumericalRadiusActiveSet A` is compact. -/
theorem isCompact_jointNumericalRadiusActiveSet {n d : ℕ} (A : MatrixTuple n d) :
    IsCompact (jointNumericalRadiusActiveSet A) := by
  have heq : jointNumericalRadiusActiveSet A =
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩
        {x : EuclideanSpace ℂ (Fin n) |
          Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) =
            jointNumericalRadius A} := by
    ext x
    simp
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).inter_right
    (isClosed_singleton.preimage (continuous_sqrt_sum_norm_inner_sq A))

/-- When `n ≥ 1`, `jointNumericalRadiusActiveSet A` is nonempty. -/
theorem nonempty_jointNumericalRadiusActiveSet {n d : ℕ} [NeZero n] (A : MatrixTuple n d) :
    (jointNumericalRadiusActiveSet A).Nonempty := by
  obtain ⟨x, hx, hxEq⟩ := exists_norm_eq_one_jointNumericalRadius_eq A
  exact ⟨x, hx, hxEq⟩

/-- The subgradient generator in `MatrixTuple n d` associated to an active unit vector `x`:
`k ↦ (ω(A)⁻¹ * ⟪x, A_k x⟫_ℂ) • (x xᴴ)`. -/
@[expose]
def jointNumericalRadiusSubgradAtom {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) : MatrixTuple n d :=
  WithLp.toLp 2 (fun k : Fin d ↦
    ((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) • rankOneSelf x)

/-- Unfolding lemma for `jointNumericalRadiusSubgradAtom`. -/
theorem jointNumericalRadiusSubgradAtom_def {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    jointNumericalRadiusSubgradAtom A x =
      WithLp.toLp 2 (fun k : Fin d ↦
        ((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) • rankOneSelf x) :=
  rfl

/-- Real inner-product pairing of `jointNumericalRadiusSubgradAtom A x` with
`B : MatrixTuple n d`. -/
theorem real_inner_jointNumericalRadiusSubgradAtom {n d : ℕ} (A B : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    ⟪jointNumericalRadiusSubgradAtom A x, B⟫_ℝ =
      (jointNumericalRadius A)⁻¹ *
        (∑ k : Fin d, star ⟪x, (A k).toEuclideanLin x⟫_ℂ * ⟪x, (B k).toEuclideanLin x⟫_ℂ).re := by
  rw [real_inner_matrixTuple_eq_sum_re_trace]
  have hterm : ∀ k : Fin d,
      ((((jointNumericalRadiusSubgradAtom A x) k)ᴴ * B k).trace).re =
        (jointNumericalRadius A)⁻¹ *
          (star ⟪x, (A k).toEuclideanLin x⟫_ℂ * ⟪x, (B k).toEuclideanLin x⟫_ℂ).re := by
    intro k
    change (((((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) •
      rankOneSelf x)ᴴ * B k).trace).re = _
    rw [re_trace_smul_rankOneSelf_conjTranspose_mul]
    have hstar : star ((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) *
        ⟪x, (B k).toEuclideanLin x⟫_ℂ =
        (((jointNumericalRadius A)⁻¹ : ℝ) : ℂ) *
          (star ⟪x, (A k).toEuclideanLin x⟫_ℂ * ⟪x, (B k).toEuclideanLin x⟫_ℂ) := by
      simp [mul_assoc]
    rw [hstar, Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum]

private abbrev TupleEuclid (n d : ℕ) :=
  EuclideanSpace ℂ (Fin d × Fin n × Fin n)

private def tupleToEuclidean (n d : ℕ) : MatrixTuple n d ≃ₗ[ℂ] TupleEuclid n d where
  toFun A := WithLp.toLp 2 (fun kij : Fin d × Fin n × Fin n ↦ A kij.1 kij.2.1 kij.2.2)
  invFun v := WithLp.toLp 2 (fun k : Fin d ↦ fun i j : Fin n ↦ v.ofLp (k, i, j))
  left_inv A := by ext k i j; rfl
  right_inv v := by ext kij; rfl
  map_add' A B := by ext kij; rfl
  map_smul' c A := by ext kij; rfl

private lemma tupleToEuclidean_real_inner (n d : ℕ) (A B : MatrixTuple n d) :
    ⟪tupleToEuclidean n d A, tupleToEuclidean n d B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, real_inner_matrixTuple_eq_sum_re_trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, tupleToEuclidean, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.inner_apply', starRingEnd_apply, mul_comm,
    RCLike.re_to_complex]

private lemma mem_tupleSubdifferential_iff_mem_euclidean {n d : ℕ} (f : MatrixTuple n d → ℝ)
    (A C : MatrixTuple n d) :
    C ∈ tupleSubdifferential f A ↔
      tupleToEuclidean n d C ∈
        TauCeti.subdifferential (innerₗ (TupleEuclid n d))
          (fun u ↦ (f ((tupleToEuclidean n d).symm u) : EReal)) (tupleToEuclidean n d A) := by
  rw [tupleSubdifferential_def,
    @TauCeti.mem_subdifferential_coe_iff _ _ _ InnerProductSpace.toNormedSpace.toModule _
      InnerProductSpace.toNormedSpace.toModule (innerₗ _),
    @TauCeti.mem_subdifferential_coe_iff _ _ _ InnerProductSpace.toNormedSpace.toModule _
      InnerProductSpace.toNormedSpace.toModule (innerₗ _)]
  refine ⟨fun h u ↦ ?_, fun h B ↦ ?_⟩
  · have hu := h ((tupleToEuclidean n d).symm u)
    rw [innerₗ_apply_apply, ← (tupleToEuclidean n d).apply_symm_apply u, ← map_sub,
      tupleToEuclidean_real_inner, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    simpa only [innerₗ_apply_apply] using hu
  · have hB := h (tupleToEuclidean n d B)
    simpa only [LinearEquiv.symm_apply_apply, innerₗ_apply_apply, ← map_sub,
      tupleToEuclidean_real_inner] using hB

private lemma neZero_n_of_matrixTuple_ne_zero {n d : ℕ} {A : MatrixTuple n d} (hA : A ≠ 0) :
    NeZero n := by
  refine ⟨fun hn ↦ hA ?_⟩
  subst hn
  ext k i j
  exact Fin.elim0 i

private lemma neZero_d_of_matrixTuple_ne_zero {n d : ℕ} {A : MatrixTuple n d} (hA : A ≠ 0) :
    NeZero d := by
  refine ⟨fun hd ↦ hA ?_⟩
  subst hd
  ext k
  exact Fin.elim0 k

private lemma jointNumericalRadius_pos_of_ne_zero {n d : ℕ} {A : MatrixTuple n d} (hA : A ≠ 0) :
    0 < jointNumericalRadius A := by
  have : NeZero n := neZero_n_of_matrixTuple_ne_zero hA
  refine lt_of_le_of_ne (jointNumericalRadius_nonneg A) ?_
  intro h0
  exact hA ((jointNumericalRadius_eq_zero_iff A).1 h0.symm)

end ActiveSetAndAtoms

/-! ### Theorem 1.1: Subdifferential and Right-Hand Directional Derivative of `ω(A)` -/

section Theorem1_1

private def doubleSphereLinear {n d : ℕ} (x : EuclideanSpace ℂ (Fin n))
    (lam : EuclideanSpace ℂ (Fin d)) : TupleEuclid n d →ₗ[ℂ] ℂ where
  toFun u := ∑ k : Fin d, lam k * ⟪x, ((tupleToEuclidean n d).symm u k).toEuclideanLin x⟫_ℂ
  map_add' u v := by
    simp only [map_add, PiLp.add_apply, LinearMap.add_apply, inner_add_right, mul_add,
      Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, PiLp.smul_apply, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply,
      smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private def doubleSphereCLM {n d : ℕ}
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d)) :
    TupleEuclid n d →L[ℝ] ℂ :=
  ((doubleSphereLinear p.1 p.2).restrictScalars ℝ).toContinuousLinearMap

private lemma doubleSphereCLM_apply {n d : ℕ}
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d)) (u : TupleEuclid n d) :
    doubleSphereCLM p u =
      ∑ k : Fin d, p.2 k * ⟪p.1, ((tupleToEuclidean n d).symm u k).toEuclideanLin p.1⟫_ℂ :=
  rfl

private lemma adjoint_doubleSphereCLM_apply {n d : ℕ}
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    ContinuousLinearMap.adjoint (doubleSphereCLM p) z =
      tupleToEuclidean n d
        (WithLp.toLp 2 (fun k : Fin d ↦ (z * star (p.2 k)) • rankOneSelf p.1)) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← (tupleToEuclidean n d).apply_symm_apply u, tupleToEuclidean_real_inner,
    real_inner_comm _ ((tupleToEuclidean n d).symm u), real_inner_matrixTuple_eq_sum_re_trace]
  set C := (tupleToEuclidean n d).symm u
  have hterm : ∀ k : Fin d,
      ((((WithLp.toLp 2 (fun j : Fin d ↦ (z * star (p.2 j)) • rankOneSelf p.1)) k)ᴴ *
        C k).trace).re =
        (star z * (p.2 k * ⟪p.1, (C k).toEuclideanLin p.1⟫_ℂ)).re := by
    intro k
    change ((((z * star (p.2 k)) • rankOneSelf p.1)ᴴ * C k).trace).re = _
    rw [re_trace_smul_rankOneSelf_conjTranspose_mul]
    have hmul : star (z * star (p.2 k)) * ⟪p.1, (C k).toEuclideanLin p.1⟫_ℂ =
        star z * (p.2 k * ⟪p.1, (C k).toEuclideanLin p.1⟫_ℂ) := by
      simp [mul_assoc]
    rw [hmul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum]
  rw [← doubleSphereCLM_apply, (tupleToEuclidean n d).apply_symm_apply,
    real_inner_eq_re_inner ℂ, RCLike.re_to_complex, RCLike.inner_apply', starRingEnd_apply,
    ← Complex.conj_re, ← Complex.star_def, star_mul, star_star]

private def conjQuadVec {n d : ℕ} (A : MatrixTuple n d) (x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ star ⟪x, (A k).toEuclideanLin x⟫_ℂ)

private lemma inner_conjQuadVec_eq_doubleSphereCLM {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin d)) :
    ⟪conjQuadVec A x, lam⟫_ℂ = doubleSphereCLM (x, lam) (tupleToEuclidean n d A) := by
  rw [PiLp.inner_apply, doubleSphereCLM_apply, LinearEquiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [conjQuadVec, RCLike.inner_apply', starRingEnd_apply, star_star]
  ring

private lemma norm_conjQuadVec {n d : ℕ} (A : MatrixTuple n d) (x : EuclideanSpace ℂ (Fin n)) :
    ‖conjQuadVec A x‖ = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [conjQuadVec, norm_inner_symm]

private lemma hilbert_cauchy_schwarz_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) (huv : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖) :
    ⟪u, v⟫_ℂ • u = ((‖u‖ ^ 2 : ℝ) : ℂ) • v := by
  have hnorm_sq : ‖⟪u, v⟫_ℂ • u - ((‖u‖ ^ 2 : ℝ) : ℂ) • v‖ ^ 2 = 0 := by
    have hre : (⟪⟪u, v⟫_ℂ • u - ((‖u‖ ^ 2 : ℝ) : ℂ) • v,
        ⟪u, v⟫_ℂ • u - ((‖u‖ ^ 2 : ℝ) : ℂ) • v⟫_ℂ).re = 0 := by
      have hid : ⟪⟪u, v⟫_ℂ • u - ((‖u‖ ^ 2 : ℝ) : ℂ) • v,
          ⟪u, v⟫_ℂ • u - ((‖u‖ ^ 2 : ℝ) : ℂ) • v⟫_ℂ =
          ((‖u‖ ^ 2 : ℝ) : ℂ) * (((‖u‖ * ‖v‖) ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, (inner_conj_symm v u).symm]
        have hcs : star ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_sub]
        have hconj_u : (starRingEnd ℂ) ((‖u‖ : ℂ) ^ 2) = (‖u‖ : ℂ) ^ 2 := by
          rw [map_pow, Complex.conj_ofReal]
        rw [hconj_u]
        calc
          (starRingEnd ℂ) ⟪u, v⟫_ℂ * (⟪u, v⟫_ℂ * (‖u‖ : ℂ) ^ 2) -
              (starRingEnd ℂ) ⟪u, v⟫_ℂ * ((‖u‖ : ℂ) ^ 2 * ⟪u, v⟫_ℂ) -
              ((‖u‖ : ℂ) ^ 2 * (⟪u, v⟫_ℂ * (starRingEnd ℂ) ⟪u, v⟫_ℂ) -
                (‖u‖ : ℂ) ^ 2 * ((‖u‖ : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2))
            = (‖u‖ : ℂ) ^ 2 *
                ((‖u‖ : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2 - (starRingEnd ℂ) ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ) := by ring
          _ = (‖u‖ : ℂ) ^ 2 * (((‖u‖ : ℂ) * (‖v‖ : ℂ)) ^ 2 - (‖⟪u, v⟫_ℂ‖ : ℂ) ^ 2) := by
                rw [Complex.star_def] at hcs
                rw [hcs, Complex.ofReal_pow]
                ring
      rw [hid, huv, sub_self, Complex.ofReal_zero, mul_zero, Complex.zero_re]
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    exact hre
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))

/-- **Theorem 1.1(i)** (`arXiv:2201.03055v2`, Theorem 1.1(i), `\label{main}`, eq. (1.3)): for
`A ≠ 0` in `MatrixTuple n d`, the subdifferential `∂ω(A)` equals the convex hull of
`{(ω(A)⁻¹ * ⟪x, A_1 x⟫) x xᴴ, ..., (ω(A)⁻¹ * ⟪x, A_d x⟫) x xᴴ}` over all active unit vectors
`x ∈ jointNumericalRadiusActiveSet A`. -/
theorem tupleSubdifferential_jointNumericalRadius_eq_convexHull {n d : ℕ}
    {A : MatrixTuple n d} (hA : A ≠ 0) :
    tupleSubdifferential jointNumericalRadius A =
      convexHull ℝ (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A) := by
  have : NeZero n := neZero_n_of_matrixTuple_ne_zero hA
  have : NeZero d := neZero_d_of_matrixTuple_ne_zero hA
  have hω_pos : 0 < jointNumericalRadius A := jointNumericalRadius_pos_of_ne_zero hA
  have hω_c : (jointNumericalRadius A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω_pos.ne'
  let e := tupleToEuclidean n d
  let J : Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d)) :=
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1
  have hJ_ne : J.Nonempty := by
    refine ⟨(EuclideanSpace.single 0 1, EuclideanSpace.single 0 1), ?_, ?_⟩ <;>
      simp [PiLp.norm_single]
  have hJ_comp : IsCompact J :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).prod
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin d)) 1)
  let f : (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d)) → TupleEuclid n d → ℝ :=
    fun p u ↦ ‖doubleSphereCLM p u‖
  have hsup_eq : ∀ u : TupleEuclid n d,
      Optimization.supEnvelope J f u = jointNumericalRadius (e.symm u) := by
    intro u
    rw [Optimization.supEnvelope_def, jointNumericalRadius_eq_sSup_sphere_sum (e.symm u)]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, J, Set.mem_prod, Metric.mem_sphere,
      dist_zero_right, Prod.exists, f, doubleSphereCLM_apply]
    exact ⟨fun ⟨x, lam, ⟨hx, hlam⟩, hr⟩ ↦ ⟨x, lam, hx, hlam, hr.symm⟩,
      fun ⟨x, lam, hx, hlam, hr⟩ ↦ ⟨x, lam, ⟨hx, hlam⟩, hr.symm⟩⟩
  have hconv : ∀ p ∈ J, ConvexOn ℝ Set.univ (f p) := fun p _ ↦
    (convexOn_norm convex_univ).comp_linearMap (doubleSphereCLM p).toLinearMap
  have hcont : ∀ u : TupleEuclid n d, ContinuousOn (fun p ↦ f p u) J := by
    intro u
    have hsum_cont : Continuous
        (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d) ↦
          ∑ k : Fin d, p.2 k * ⟪p.1, (e.symm u k).toEuclideanLin p.1⟫_ℂ) := by
      classical
      refine Finset.univ.induction_on continuous_const fun k s hk ih ↦ ?_
      simp only [Finset.sum_insert hk]
      have hlam : Continuous
          (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d) ↦ p.2 k) :=
        (continuous_apply k).comp
          ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).continuous.comp continuous_snd)
      have hinner : Continuous
          (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin d) ↦
            ⟪p.1, (e.symm u k).toEuclideanLin p.1⟫_ℂ) :=
        continuous_fst.inner
          ((LinearMap.continuous_of_finiteDimensional (e.symm u k).toEuclideanLin).comp
            continuous_fst)
      exact (hlam.mul hinner).add ih
    exact (continuous_norm.comp hsum_cont).continuousOn
  have hdanskin := subdifferential_innerₗ_sup_compact_continuous_eq_convexHull hJ_ne hJ_comp
    hconv hcont (e A)
  have hsup_fun : Optimization.supEnvelope J f = fun u ↦ jointNumericalRadius (e.symm u) :=
    funext hsup_eq
  rw [hsup_fun] at hdanskin
  ext D
  rw [mem_tupleSubdifferential_iff_mem_euclidean, hdanskin]
  have hlin_hull :
      (e.symm.restrictScalars ℝ).toLinearMap ''
        convexHull ℝ (⋃ p ∈ Optimization.activeSupSet J f (e A),
          TauCeti.subdifferential (innerₗ (TupleEuclid n d)) (fun u ↦ (f p u : EReal)) (e A)) =
      convexHull ℝ (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A) := by
    rw [LinearMap.image_convexHull]
    congr 1
    ext C
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, ⟨⟨x, lam⟩, hpAct, hw⟩, rfl⟩
      have hpJ : (x, lam) ∈ J := hpAct.1
      have hx : ‖x‖ = 1 := by simpa [J, dist_zero_right] using hpJ.1
      have hlam : ‖lam‖ = 1 := by simpa [J, dist_zero_right] using hpJ.2
      have hfA : ‖doubleSphereCLM (x, lam) (e A)‖ = jointNumericalRadius A := by
        have h1 : f (x, lam) (e A) = Optimization.supEnvelope J f (e A) := hpAct.2
        rw [hsup_eq, e.symm_apply_apply] at h1
        exact h1
      have hinner_norm : ‖⟪conjQuadVec A x, lam⟫_ℂ‖ = jointNumericalRadius A := by
        rw [inner_conjQuadVec_eq_doubleSphereCLM, hfA]
      have hv_le : ‖conjQuadVec A x‖ ≤ jointNumericalRadius A := by
        rw [norm_conjQuadVec]
        exact (jointNumericalRadius_le_iff hω_pos.le).1 le_rfl x hx
      have hv_ge : jointNumericalRadius A ≤ ‖conjQuadVec A x‖ := by
        calc
          jointNumericalRadius A = ‖⟪conjQuadVec A x, lam⟫_ℂ‖ := hinner_norm.symm
          _ ≤ ‖conjQuadVec A x‖ * ‖lam‖ := norm_inner_le_norm _ _
          _ = ‖conjQuadVec A x‖ := by rw [hlam, mul_one]
      have hv_eq : ‖conjQuadVec A x‖ = jointNumericalRadius A := le_antisymm hv_le hv_ge
      have hxAct : x ∈ jointNumericalRadiusActiveSet A :=
        ⟨hx, (norm_conjQuadVec A x).symm.trans hv_eq⟩
      have hz_ne : doubleSphereCLM (x, lam) (e A) ≠ 0 := norm_ne_zero_iff.1 (hfA ▸ hω_pos.ne')
      dsimp only [f] at hw
      rw [show (fun u : TupleEuclid n d ↦ (‖doubleSphereCLM (x, lam) u‖ : EReal)) =
          fun u : TupleEuclid n d ↦ (‖doubleSphereCLM (x, lam) u + 0‖ : EReal) by simp,
        subdifferential_innerₗ_comp_affine_eq (doubleSphereCLM (x, lam)) 0
          (convexOn_norm convex_univ) (e A)] at hw
      simp only [add_zero, subdifferential_innerₗ_norm_complex_of_ne_zero hz_ne,
        Set.mem_image, Set.mem_singleton_iff] at hw
      obtain ⟨z₀, rfl, rfl⟩ := hw
      refine ⟨x, hxAct, ?_⟩
      rw [adjoint_doubleSphereCLM_apply, hfA]
      change jointNumericalRadiusSubgradAtom A x =
        e.symm (e (WithLp.toLp 2 (fun k : Fin d ↦
          ((doubleSphereCLM (x, lam) (e A) / (jointNumericalRadius A : ℂ)) * star (lam.ofLp k)) •
            rankOneSelf x)))
      rw [e.symm_apply_apply]
      refine PiLp.ext fun k ↦ ?_
      simp only [jointNumericalRadiusSubgradAtom_def]
      congr 1
      have hcs_eq : ⟪conjQuadVec A x, lam⟫_ℂ • conjQuadVec A x =
          ((‖conjQuadVec A x‖ ^ 2 : ℝ) : ℂ) • lam :=
        hilbert_cauchy_schwarz_eq_smul (conjQuadVec A x) lam
          (by rw [hinner_norm, hv_eq, hlam, mul_one])
      have hk : star (⟪conjQuadVec A x, lam⟫_ℂ * (conjQuadVec A x).ofLp k) =
          star (((‖conjQuadVec A x‖ ^ 2 : ℝ) : ℂ) * lam.ofLp k) :=
        congr_arg (fun u : EuclideanSpace ℂ (Fin d) ↦ star (u.ofLp k)) hcs_eq
      change star (⟪conjQuadVec A x, lam⟫_ℂ * star ⟪x, (A k).toEuclideanLin x⟫_ℂ) =
        star (((‖conjQuadVec A x‖ ^ 2 : ℝ) : ℂ) * lam.ofLp k) at hk
      simp only [star_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal] at hk
      have hinner_val : ⟪conjQuadVec A x, lam⟫_ℂ = doubleSphereCLM (x, lam) (e A) :=
        inner_conjQuadVec_eq_doubleSphereCLM A x lam
      have hnorm_inner_sq :
          doubleSphereCLM (x, lam) (e A) * star (doubleSphereCLM (x, lam) (e A)) =
            ((jointNumericalRadius A : ℂ) ^ 2) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hfA, Complex.ofReal_pow]
      have hk' : ((‖conjQuadVec A x‖ ^ 2 : ℝ) : ℂ) * star (lam.ofLp k) =
          star (doubleSphereCLM (x, lam) (e A)) * ⟪x, (A k).toEuclideanLin x⟫_ℂ := by
        calc
          ((‖conjQuadVec A x‖ ^ 2 : ℝ) : ℂ) * star (lam.ofLp k) =
              (starRingEnd ℂ) (lam.ofLp k) * ((‖conjQuadVec A x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm]
          _ = ⟪x, (A k).toEuclideanLin x⟫_ℂ * (starRingEnd ℂ) ⟪conjQuadVec A x, lam⟫_ℂ := hk.symm
          _ = star (doubleSphereCLM (x, lam) (e A)) * ⟪x, (A k).toEuclideanLin x⟫_ℂ := by
            rw [Complex.star_def, hinner_val, mul_comm]
      have hmul_eq : ((jointNumericalRadius A : ℂ) ^ 2) *
          ((doubleSphereCLM (x, lam) (e A) / (jointNumericalRadius A : ℂ)) * star (lam.ofLp k)) =
          ((jointNumericalRadius A : ℂ) ^ 2) *
            ((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) := by
        calc
          ((jointNumericalRadius A : ℂ) ^ 2) *
              ((doubleSphereCLM (x, lam) (e A) / (jointNumericalRadius A : ℂ)) * star (lam.ofLp k))
            = (doubleSphereCLM (x, lam) (e A) / (jointNumericalRadius A : ℂ)) *
                (((jointNumericalRadius A : ℂ) ^ 2) * star (lam.ofLp k)) := by ring
          _ = (doubleSphereCLM (x, lam) (e A) / (jointNumericalRadius A : ℂ)) *
                (star (doubleSphereCLM (x, lam) (e A)) * ⟪x, (A k).toEuclideanLin x⟫_ℂ) := by
                rw [← hv_eq, ← Complex.ofReal_pow, hk']
          _ = ((doubleSphereCLM (x, lam) (e A) * star (doubleSphereCLM (x, lam) (e A))) /
                (jointNumericalRadius A : ℂ)) * ⟪x, (A k).toEuclideanLin x⟫_ℂ := by ring
          _ = (((jointNumericalRadius A : ℂ) ^ 2) / (jointNumericalRadius A : ℂ)) *
                ⟪x, (A k).toEuclideanLin x⟫_ℂ := by rw [hnorm_inner_sq]
          _ = ((jointNumericalRadius A : ℂ) ^ 2) *
                ((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) := by
                field_simp [hω_c]
      exact mul_left_cancel₀ (pow_ne_zero 2 hω_c) hmul_eq.symm
    · rintro ⟨x, hxAct, rfl⟩
      let lam : EuclideanSpace ℂ (Fin d) := ((jointNumericalRadius A : ℂ)⁻¹) • conjQuadVec A x
      have hv_eq : ‖conjQuadVec A x‖ = jointNumericalRadius A :=
        (norm_conjQuadVec A x).trans hxAct.2
      have hlam_norm : ‖lam‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hω_pos, hv_eq, inv_mul_cancel₀ hω_pos.ne']
      have hinner_val : doubleSphereCLM (x, lam) (e A) = (jointNumericalRadius A : ℂ) := by
        rw [← inner_conjQuadVec_eq_doubleSphereCLM]
        simp only [lam, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_eq,
          RCLike.ofReal_eq_complex_ofReal]
        field_simp [hω_c]
      have hfA : ‖doubleSphereCLM (x, lam) (e A)‖ = jointNumericalRadius A := by
        rw [hinner_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos]
      have hpAct : (x, lam) ∈ Optimization.activeSupSet J f (e A) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simpa [Metric.mem_sphere, dist_zero_right] using hxAct.1
        · simpa [Metric.mem_sphere, dist_zero_right] using hlam_norm
        · rw [hsup_eq, e.symm_apply_apply]
          exact hfA
      have hz_ne : doubleSphereCLM (x, lam) (e A) ≠ 0 := norm_ne_zero_iff.1 (hfA ▸ hω_pos.ne')
      have hadj_atom :
          ContinuousLinearMap.adjoint (doubleSphereCLM (x, lam))
              (doubleSphereCLM (x, lam) (e A) / (‖doubleSphereCLM (x, lam) (e A)‖ : ℂ)) =
            e (jointNumericalRadiusSubgradAtom A x) := by
        rw [adjoint_doubleSphereCLM_apply, hfA, hinner_val, div_self hω_c]
        simp only [one_mul]
        congr 1
        refine PiLp.ext fun k ↦ ?_
        simp only [jointNumericalRadiusSubgradAtom_def]
        congr 1
        simp only [lam, PiLp.smul_apply, conjQuadVec, smul_eq_mul, star_mul, Complex.star_def,
          map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply]
        ring
      refine ⟨e (jointNumericalRadiusSubgradAtom A x), ⟨(x, lam), hpAct, ?_⟩,
        e.symm_apply_apply _⟩
      dsimp only [f]
      rw [show (fun u : TupleEuclid n d ↦ (‖doubleSphereCLM (x, lam) u‖ : EReal)) =
          fun u : TupleEuclid n d ↦ (‖doubleSphereCLM (x, lam) u + 0‖ : EReal) by simp,
        subdifferential_innerₗ_comp_affine_eq (doubleSphereCLM (x, lam)) 0
          (convexOn_norm convex_univ) (e A)]
      simp only [add_zero, subdifferential_innerₗ_norm_complex_of_ne_zero hz_ne,
        Set.mem_image, Set.mem_singleton_iff]
      exact ⟨_, rfl, hadj_atom⟩
  rw [← hlin_hull]
  simp only [Set.mem_image, LinearEquiv.coe_coe]
  exact ⟨fun h ↦ ⟨e D, h, e.symm_apply_apply D⟩,
    fun ⟨w, hw, hwc⟩ ↦ hwc ▸ (e.apply_symm_apply w).symm ▸ hw⟩

/-- **Theorem 1.1(ii)** (`arXiv:2201.03055v2`, Theorem 1.1(ii), `\label{main}`): for `A ≠ 0` and
`B` in `MatrixTuple n d`, the forward difference quotient `(ω(A + t B) - ω(A)) / t` converges as
`t → 0⁺` to the attained maximum
`max { ω(A)⁻¹ * Re ∑ k, conj ⟪x, A_k x⟫ * ⟪x, B_k x⟫ : x ∈ jointNumericalRadiusActiveSet A }`. -/
theorem tendsto_rightSlope_jointNumericalRadius_eq_sSup {n d : ℕ}
    {A : MatrixTuple n d} (hA : A ≠ 0) (B : MatrixTuple n d) :
    let S : Set ℝ :=
      (fun x : EuclideanSpace ℂ (Fin n) ↦
        (jointNumericalRadius A)⁻¹ *
          (∑ k : Fin d, star ⟪x, (A k).toEuclideanLin x⟫_ℂ * ⟪x, (B k).toEuclideanLin x⟫_ℂ).re) ''
        jointNumericalRadiusActiveSet A
    Filter.Tendsto (fun t : ℝ ↦ (jointNumericalRadius (A + t • B) - jointNumericalRadius A) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sSup S)) ∧
      IsGreatest S (sSup S) := by
  have : NeZero n := neZero_n_of_matrixTuple_ne_zero hA
  intro S
  let e := tupleToEuclidean n d
  let fE : TupleEuclid n d → ℝ := fun u ↦ jointNumericalRadius (e.symm u)
  have hfE : ConvexOn ℝ Set.univ fE :=
    (convexOn_jointNumericalRadius (n := n) (d := d)).comp_linearMap
      ((e.symm.restrictScalars ℝ).toLinearMap)
  have hdir := tendsto_rightSlope_innerₗ_eq_sSup_subdifferential hfE (e A) (e B)
  have hslope_eq : (fun t : ℝ ↦ (fE (e A + t • e B) - fE (e A)) / t) =
      fun t : ℝ ↦ (jointNumericalRadius (A + t • B) - jointNumericalRadius A) / t := by
    ext t
    have hlin : e.symm (e A + t • e B) = A + t • B := by
      have hsmul : e.symm (t • e B) = t • B :=
        ((e.symm.restrictScalars ℝ).map_smul t (e B)).trans (by simp [e])
      rw [map_add, e.symm_apply_apply, hsmul]
    simp only [fE, hlin, e.symm_apply_apply]
  have himg_eq :
      ((fun u : TupleEuclid n d ↦ ⟪u, e B⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (TupleEuclid n d)) (fun x ↦ (fE x : EReal)) (e A)) =
      ((fun C : MatrixTuple n d ↦ ⟪C, B⟫_ℝ) '' tupleSubdifferential jointNumericalRadius A) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨e.symm u, (mem_tupleSubdifferential_iff_mem_euclidean _ A (e.symm u)).2
        (by simpa [e, fE] using hu), ?_⟩
      rw [← tupleToEuclidean_real_inner, e.apply_symm_apply]
    · rintro ⟨C, hC, rfl⟩
      refine ⟨e C, (mem_tupleSubdifferential_iff_mem_euclidean _ A C).1 hC,
        tupleToEuclidean_real_inner n d C B⟩
  rw [hslope_eq, himg_eq] at hdir
  have hS_ne : S.Nonempty := (nonempty_jointNumericalRadiusActiveSet A).image _
  have hφ_cont : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
      (jointNumericalRadius A)⁻¹ *
        (∑ k : Fin d, star ⟪x, (A k).toEuclideanLin x⟫_ℂ * ⟪x, (B k).toEuclideanLin x⟫_ℂ).re) := by
    have hsum_cont : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
        ∑ k : Fin d, star ⟪x, (A k).toEuclideanLin x⟫_ℂ * ⟪x, (B k).toEuclideanLin x⟫_ℂ) := by
      classical
      refine Finset.univ.induction_on continuous_const fun k s hk ih ↦ ?_
      simp only [Finset.sum_insert hk]
      have hA_k : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ ⟪x, (A k).toEuclideanLin x⟫_ℂ) :=
        continuous_id.inner (LinearMap.continuous_of_finiteDimensional (A k).toEuclideanLin)
      have hB_k : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦ ⟪x, (B k).toEuclideanLin x⟫_ℂ) :=
        continuous_id.inner (LinearMap.continuous_of_finiteDimensional (B k).toEuclideanLin)
      exact ((continuous_star.comp hA_k).mul hB_k).add ih
    exact continuous_const.mul (Complex.continuous_re.comp hsum_cont)
  have hS_comp : IsCompact S := (isCompact_jointNumericalRadiusActiveSet A).image hφ_cont
  have hS_great : IsGreatest S (sSup S) := hS_comp.isGreatest_sSup hS_ne
  have hS_eq_atoms :
      S = (fun C : MatrixTuple n d ↦ ⟪C, B⟫_ℝ) ''
        (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun x _ ↦ (real_inner_jointNumericalRadiusSubgradAtom A B x).symm
  have hsup_eq :
      sSup ((fun C : MatrixTuple n d ↦ ⟪C, B⟫_ℝ) '' tupleSubdifferential jointNumericalRadius A) =
        sSup S := by
    refine le_antisymm ?_ ?_
    · refine csSup_le hdir.2.nonempty ?_
      rintro _ ⟨C, hC, rfl⟩
      rw [tupleSubdifferential_jointNumericalRadius_eq_convexHull hA] at hC
      have hconv_half : Convex ℝ {C : MatrixTuple n d | ⟪C, B⟫_ℝ ≤ sSup S} := by
        have hsmul_inner : ∀ (r : ℝ) (C : MatrixTuple n d), ⟪r • C, B⟫_ℝ = r * ⟪C, B⟫_ℝ := by
          intro r C
          rw [real_inner_matrixTuple_eq_sum_re_trace, real_inner_matrixTuple_eq_sum_re_trace,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Matrix.conjTranspose_smul, Complex.real_smul]
        intro C₁ h₁ C₂ h₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rw [inner_add_left, hsmul_inner, hsmul_inner]
        calc
          a * ⟪C₁, B⟫_ℝ + b * ⟪C₂, B⟫_ℝ ≤ a * sSup S + b * sSup S := by gcongr
          _ = (a + b) * sSup S := by ring
          _ = sSup S := by rw [hab, one_mul]
      refine convexHull_min ?_ hconv_half hC
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq, real_inner_jointNumericalRadiusSubgradAtom]
      exact hS_great.2 ⟨x, hx, rfl⟩
    · refine csSup_le hS_ne fun r hr ↦ ?_
      rw [hS_eq_atoms] at hr
      obtain ⟨C, ⟨x, hx, rfl⟩, rfl⟩ := hr
      refine hdir.2.2 ⟨jointNumericalRadiusSubgradAtom A x, ?_, rfl⟩
      rw [tupleSubdifferential_jointNumericalRadius_eq_convexHull hA]
      exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  rw [hsup_eq] at hdir
  exact ⟨hdir.1, hS_great⟩

end Theorem1_1

/-! ### Theorem 1.3: Best Approximation by Diagonal-Scalar Multiples -/

section Theorem1_3

/-- Componentwise scalar multiplication `(λ_1 B_1, ..., λ_d B_d)` of `B : MatrixTuple n d` by
`lam : EuclideanSpace ℂ (Fin d)`. -/
@[expose]
def tupleScalarMul {n d : ℕ} (lam : EuclideanSpace ℂ (Fin d)) (B : MatrixTuple n d) :
    MatrixTuple n d :=
  WithLp.toLp 2 (fun k : Fin d ↦ lam k • B k)

/-- Unfolding lemma for `tupleScalarMul`. -/
theorem tupleScalarMul_def {n d : ℕ} (lam : EuclideanSpace ℂ (Fin d)) (B : MatrixTuple n d) :
    tupleScalarMul lam B = WithLp.toLp 2 (fun k : Fin d ↦ lam k • B k) :=
  rfl

/-- Componentwise evaluation of `tupleScalarMul`. -/
@[simp]
theorem tupleScalarMul_apply {n d : ℕ} (lam : EuclideanSpace ℂ (Fin d)) (B : MatrixTuple n d)
    (k : Fin d) :
    tupleScalarMul lam B k = lam k • B k :=
  rfl

private def tupleScalarMulCLM {n d : ℕ} (B : MatrixTuple n d) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] TupleEuclid n d :=
  ({ toFun := fun lam ↦ tupleToEuclidean n d (tupleScalarMul lam B)
     map_add' := fun lam₁ lam₂ ↦ by
       rw [← map_add]
       congr 1
       ext k i j; simp [add_mul]
     map_smul' := fun c lam ↦ by
       have hsmul : tupleScalarMul (c • lam) B = c • tupleScalarMul lam B := by
         ext k i j
         simp [Complex.real_smul, mul_assoc]
       rw [RingHom.id_apply, hsmul]
       exact ((tupleToEuclidean n d).restrictScalars ℝ).map_smul c (tupleScalarMul lam B) } :
      EuclideanSpace ℂ (Fin d) →ₗ[ℝ] TupleEuclid n d).toContinuousLinearMap

private lemma adjoint_tupleScalarMulCLM_apply {n d : ℕ} (B C : MatrixTuple n d) :
    ContinuousLinearMap.adjoint (tupleScalarMulCLM B) (tupleToEuclidean n d C) =
      WithLp.toLp 2 (fun k : Fin d ↦ star (((C k)ᴴ * B k).trace)) := by
  refine ext_inner_left ℝ fun lam ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (tupleToEuclidean n d C)]
  change ⟪tupleToEuclidean n d C, tupleToEuclidean n d (tupleScalarMul lam B)⟫_ℝ = _
  rw [tupleToEuclidean_real_inner, real_inner_matrixTuple_eq_sum_re_trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (((C k)ᴴ * (lam k • B k)).trace).re = ⟪lam k, star (((C k)ᴴ * B k).trace)⟫_ℝ
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, real_inner_eq_re_inner,
    RCLike.inner_apply', starRingEnd_apply, RCLike.re_to_complex]
  conv_rhs => rw [mul_comm]
  rw [← star_mul, Complex.star_def, Complex.conj_re]

/-- **Theorem 1.3** (`arXiv:2201.03055v2`, Theorem 1.3, `\label{101010}`): for `n ≥ 1` and
`A, B : MatrixTuple n d`, `ω(A + λ B) ≥ ω(A)` for all `λ ∈ ℂ^d` if and only if there exist `h ≥ 1`
active unit vectors `x_1, ..., x_h ∈ jointNumericalRadiusActiveSet A` and positive weights
`t_1, ..., t_h > 0` summing to `1` such that
`∑_{i=1}^h t_i conj ⟪x_i, A_k x_i⟫ ⟪x_i, B_k x_i⟫ = 0` for every `k : Fin d`. -/
theorem forall_jointNumericalRadius_add_tupleScalarMul_ge_iff {n d : ℕ} [NeZero n]
    (A B : MatrixTuple n d) :
    (∀ lam : EuclideanSpace ℂ (Fin d),
        jointNumericalRadius A ≤ jointNumericalRadius (A + tupleScalarMul lam B)) ↔
      ∃ (h : ℕ) (x : Fin h → EuclideanSpace ℂ (Fin n)) (t : Fin h → ℝ),
        1 ≤ h ∧ (∀ i : Fin h, x i ∈ jointNumericalRadiusActiveSet A) ∧
          (∀ i : Fin h, 0 < t i) ∧ (∑ i : Fin h, t i) = 1 ∧
          ∀ k : Fin d,
            ∑ i : Fin h,
              (t i : ℂ) * star ⟪x i, (A k).toEuclideanLin (x i)⟫_ℂ *
                ⟪x i, (B k).toEuclideanLin (x i)⟫_ℂ = 0 := by
  by_cases hA : A = 0
  · subst hA
    constructor
    · intro _
      refine ⟨1, fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ 1, le_rfl, ?_, ?_, ?_, ?_⟩
      · intro _; simp [PiLp.norm_single]
      · intro _; exact zero_lt_one
      · simp
      · intro k; simp
    · intro _ lam
      simp [jointNumericalRadius_nonneg]
  · have hω_pos : 0 < jointNumericalRadius A := jointNumericalRadius_pos_of_ne_zero hA
    have hω_c : (jointNumericalRadius A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω_pos.ne'
    let e := tupleToEuclidean n d
    let T₁ := tupleScalarMulCLM B
    let fE : TupleEuclid n d → ℝ := fun u ↦ jointNumericalRadius (e.symm u)
    have hfE : ConvexOn ℝ Set.univ fE :=
      (convexOn_jointNumericalRadius (n := n) (d := d)).comp_linearMap
        ((e.symm.restrictScalars ℝ).toLinearMap)
    have hT₁_apply (lam : EuclideanSpace ℂ (Fin d)) :
        e.symm (T₁ lam + e A) = A + tupleScalarMul lam B := by
      change e.symm (e (tupleScalarMul lam B) + e A) = _
      rw [← map_add, e.symm_apply_apply, add_comm]
    have hmin_iff :
        (∀ lam : EuclideanSpace ℂ (Fin d),
            jointNumericalRadius A ≤ jointNumericalRadius (A + tupleScalarMul lam B)) ↔
          (0 : EuclideanSpace ℂ (Fin d)) ∈
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin d)))
              (fun lam ↦ (fE (T₁ lam + e A) : EReal)) 0 := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      refine ⟨fun h lam ↦ ?_, fun h lam ↦ ?_⟩
      · dsimp only [fE]
        rw [hT₁_apply 0, hT₁_apply lam, sub_zero, innerₗ_apply_apply, inner_zero_right, add_zero]
        have h0 : tupleScalarMul (0 : EuclideanSpace ℂ (Fin d)) B = 0 := by ext k; simp
        rw [h0, add_zero]
        exact h lam
      · have hlam := h lam
        dsimp only [fE] at hlam
        rw [hT₁_apply 0, hT₁_apply lam, sub_zero, innerₗ_apply_apply, inner_zero_right,
          add_zero] at hlam
        have h0 : tupleScalarMul (0 : EuclideanSpace ℂ (Fin d)) B = 0 := by ext k; simp
        rwa [h0, add_zero] at hlam
    let ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d) :=
      fun x ↦ WithLp.toLp 2 (fun k : Fin d ↦
        (jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ *
          star ⟪x, (B k).toEuclideanLin x⟫_ℂ)
    have hadj_atom : ∀ x : EuclideanSpace ℂ (Fin n),
        ContinuousLinearMap.adjoint T₁ (e (jointNumericalRadiusSubgradAtom A x)) = ψ x := by
      intro x
      rw [adjoint_tupleScalarMulCLM_apply]
      ext k
      change star ((((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) •
        rankOneSelf x)ᴴ * B k).trace = _
      rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
        trace_rankOneSelf_conjTranspose_mul]
      simp only [ψ, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        starRingEnd_self_apply]
      ring
    have hsub_eq :
        TauCeti.subdifferential (innerₗ (TupleEuclid n d)) (fun u ↦ (fE u : EReal)) (e A) =
          e '' tupleSubdifferential jointNumericalRadius A := by
      ext u
      conv_lhs => rw [← e.apply_symm_apply u]
      rw [← mem_tupleSubdifferential_iff_mem_euclidean]
      simp only [e, Set.mem_image]
      exact ⟨fun h ↦ ⟨(tupleToEuclidean n d).symm u, h, (tupleToEuclidean n d).apply_symm_apply u⟩,
        fun ⟨C, hC, hCu⟩ ↦ by
          have hCeq : C = (tupleToEuclidean n d).symm u :=
            (tupleToEuclidean n d).eq_symm_apply.2 hCu
          subst hCeq
          simpa only [(tupleToEuclidean n d).symm_apply_apply] using hC⟩
    have hzero_hull :
        (0 : EuclideanSpace ℂ (Fin d)) ∈
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin d)))
              (fun lam ↦ (fE (T₁ lam + e A) : EReal)) 0 ↔
          (0 : EuclideanSpace ℂ (Fin d)) ∈
            convexHull ℝ (ψ '' jointNumericalRadiusActiveSet A) := by
      rw [subdifferential_innerₗ_comp_affine_eq T₁ (e A) hfE 0, map_zero, zero_add, hsub_eq,
        tupleSubdifferential_jointNumericalRadius_eq_convexHull hA]
      have himg :
          ContinuousLinearMap.adjoint T₁ ''
              (e '' convexHull ℝ
                (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A)) =
            convexHull ℝ (ψ '' jointNumericalRadiusActiveSet A) := by
        rw [← Set.image_comp]
        have hcomp :
            ((ContinuousLinearMap.adjoint T₁).toLinearMap ∘ₗ
              (e.restrictScalars ℝ).toLinearMap) ''
                convexHull ℝ
                  (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A) =
              convexHull ℝ (ψ '' jointNumericalRadiusActiveSet A) := by
          rw [LinearMap.image_convexHull, ← Set.image_comp]
          congr 1
          exact Set.image_congr fun x _ ↦ hadj_atom x
        exact hcomp
      rw [himg]
    rw [hmin_iff, hzero_hull]
    constructor
    · intro h0
      classical
      rw [mem_convexHull_iff_exists_fintype] at h0
      obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hz_comb⟩ := h0
      let S : Finset ι := Finset.univ.filter (fun i ↦ 0 < w i)
      have hS_ne : S.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hw0 : ∀ i : ι, w i = 0 := fun i ↦ by
          have hiS : i ∉ S := hne ▸ Finset.notMem_empty i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
          exact le_antisymm hiS (hw_nonneg i)
        simp [hw0] at hw_sum
      let eqv : Fin S.card ≃ S := S.equivFin.symm
      choose x_of hx_act hx_eq using fun i : ι ↦ hz_mem i
      refine ⟨S.card, fun j ↦ x_of (eqv j).1, fun j ↦ w (eqv j).1,
        Finset.card_pos.2 hS_ne, fun j ↦ hx_act (eqv j).1,
        fun j ↦ (Finset.mem_filter.1 (eqv j).2).2, ?_, ?_⟩
      · calc
          ∑ j : Fin S.card, w (eqv j).1 = ∑ p : S, w p.1 :=
            Equiv.sum_comp eqv (fun p : S ↦ w p.1)
          _ = ∑ i ∈ S, w i := Finset.sum_coe_sort S w
          _ = ∑ i ∈ Finset.univ, w i :=
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              exact le_antisymm hi (hw_nonneg i)
          _ = 1 := hw_sum
      · intro k
        have hcoord : (∑ p : S, w p.1 • z p.1).ofLp k = 0 := by
          have hsumS : ∑ p : S, w p.1 • z p.1 = ∑ i ∈ S, w i • z i :=
            Finset.sum_coe_sort S (fun i ↦ w i • z i)
          have hsumU : ∑ i ∈ S, w i • z i = ∑ i ∈ Finset.univ, w i • z i :=
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              rw [le_antisymm hi (hw_nonneg i), zero_smul]
          rw [hsumS, hsumU, hz_comb]
          rfl
        have hsum_j :
            ∑ j : Fin S.card,
              (w (eqv j).1 : ℂ) * ((jointNumericalRadius A : ℂ)⁻¹ *
                ⟪x_of (eqv j).1, (A k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ *
                star ⟪x_of (eqv j).1, (B k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ) = 0 := by
          have hcomp := Equiv.sum_comp eqv (fun p : S ↦ (w p.1 : ℂ) * (z p.1).ofLp k)
          have hterm_eq : ∀ j : Fin S.card,
              (w (eqv j).1 : ℂ) * ((jointNumericalRadius A : ℂ)⁻¹ *
                ⟪x_of (eqv j).1, (A k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ *
                star ⟪x_of (eqv j).1, (B k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ) =
              (w (eqv j).1 : ℂ) * (z (eqv j).1).ofLp k := fun j ↦ by
            rw [← hx_eq (eqv j).1]
          simp_rw [hterm_eq]
          rw [hcomp]
          have hofLp : (∑ p : S, w p.1 • z p.1).ofLp k =
              ∑ p : S, (w p.1 : ℂ) * (z p.1).ofLp k := by
            simp [Complex.real_smul]
          rw [← hofLp, hcoord]
        have hstar_sum := congr_arg star hsum_j
        simp only [map_sum, map_zero, Complex.star_def, map_mul, map_inv₀,
          Complex.conj_ofReal, starRingEnd_self_apply] at hstar_sum
        have hfactor :
            ((jointNumericalRadius A : ℂ)⁻¹) *
              ∑ j : Fin S.card,
                (w (eqv j).1 : ℂ) * star ⟪x_of (eqv j).1, (A k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ *
                  ⟪x_of (eqv j).1, (B k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ = 0 := by
          rw [Finset.mul_sum]
          convert hstar_sum using 2 with j _
          simp only [Complex.star_def]
          ring
        exact (mul_eq_zero.1 hfactor).resolve_left (inv_ne_zero hω_c)
    · rintro ⟨h, x, t, _, hx_act, ht_pos, ht_sum, horth⟩
      have hcomb : ∑ i : Fin h, t i • ψ (x i) = 0 := by
        ext k
        simp only [PiLp.zero_apply]
        have hofLp : (∑ i : Fin h, t i • ψ (x i)).ofLp k =
            ∑ i : Fin h, (t i : ℂ) * (ψ (x i)).ofLp k := by
          simp [Complex.real_smul]
        rw [hofLp]
        have hstar := congr_arg star (horth k)
        simp only [map_sum, map_zero, Complex.star_def, map_mul, Complex.conj_ofReal,
          starRingEnd_self_apply] at hstar
        have hmul := congr_arg (fun z : ℂ ↦ (jointNumericalRadius A : ℂ)⁻¹ * z) hstar
        simp only [mul_zero, Finset.mul_sum] at hmul
        convert hmul using 2 with i _
        simp only [ψ, Complex.star_def]
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (ψ '' jointNumericalRadiusActiveSet A)).sum_mem
        (fun i _ ↦ (ht_pos i).le) ht_sum
        (fun i _ ↦ subset_convexHull ℝ _ ⟨x i, hx_act i, rfl⟩)

end Theorem1_3

/-! ### Birkhoff–James Orthogonality and Theorem 1.2 -/

section BirkhoffJamesAndTheorem1_2

/-- Birkhoff–James orthogonality of `x` to a subspace `W` in a seminormed space:
`‖x‖ ≤ ‖x + y‖` for all `y ∈ W`. -/
def IsBirkhoffJamesOrthogonalToSubspace {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) (W : Submodule 𝕜 X) : Prop :=
  ∀ y ∈ W, ‖x‖ ≤ ‖x + y‖

/-- Unfolding lemma for `IsBirkhoffJamesOrthogonalToSubspace`. -/
theorem isBirkhoffJamesOrthogonalToSubspace_def {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) (W : Submodule 𝕜 X) :
    IsBirkhoffJamesOrthogonalToSubspace x W ↔ ∀ y ∈ W, ‖x‖ ≤ ‖x + y‖ :=
  Iff.rfl

/-- Birkhoff–James orthogonality of `x` to `z` in a seminormed space:
`‖x‖ ≤ ‖x + λ • z‖` for all scalars `λ : 𝕜`. -/
def IsBirkhoffJamesOrthogonal {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x z : X) : Prop :=
  ∀ lam : 𝕜, ‖x‖ ≤ ‖x + lam • z‖

/-- Unfolding lemma for `IsBirkhoffJamesOrthogonal`. -/
theorem isBirkhoffJamesOrthogonal_def {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x z : X) :
    IsBirkhoffJamesOrthogonal (𝕜 := 𝕜) x z ↔ ∀ lam : 𝕜, ‖x‖ ≤ ‖x + lam • z‖ :=
  Iff.rfl

/-- `x` is Birkhoff–James orthogonal to `z` iff `x` is Birkhoff–James orthogonal to the
one-dimensional subspace `𝕜 ∙ z`. -/
theorem isBirkhoffJamesOrthogonal_iff_toSubspace_span {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x z : X) :
    IsBirkhoffJamesOrthogonal (𝕜 := 𝕜) x z ↔
      IsBirkhoffJamesOrthogonalToSubspace x (Submodule.span 𝕜 ({z} : Set X)) := by
  simp only [isBirkhoffJamesOrthogonal_def, isBirkhoffJamesOrthogonalToSubspace_def,
    Submodule.mem_span_singleton]
  exact ⟨fun h _ ⟨lam, hlam⟩ ↦ hlam ▸ h lam, fun h lam ↦ h (lam • z) ⟨lam, rfl⟩⟩

/-- Birkhoff–James orthogonality `A ⊥_{ω} B` in `(MatrixTuple n d, jointNumericalRadius)`:
`jointNumericalRadius A ≤ jointNumericalRadius (A + λ • B)` for all `λ : ℂ`. -/
def IsJointNumericalRadiusOrthogonal {n d : ℕ} (A B : MatrixTuple n d) : Prop :=
  ∀ lam : ℂ, jointNumericalRadius A ≤ jointNumericalRadius (A + lam • B)

/-- Unfolding lemma for `IsJointNumericalRadiusOrthogonal`. -/
theorem isJointNumericalRadiusOrthogonal_def {n d : ℕ} (A B : MatrixTuple n d) :
    IsJointNumericalRadiusOrthogonal A B ↔
      ∀ lam : ℂ, jointNumericalRadius A ≤ jointNumericalRadius (A + lam • B) :=
  Iff.rfl

private def smulTupleCLM {n d : ℕ} (B : MatrixTuple n d) : ℂ →L[ℝ] TupleEuclid n d :=
  ({ toFun := fun lam ↦ tupleToEuclidean n d (lam • B)
     map_add' := fun lam₁ lam₂ ↦ by rw [add_smul, map_add]
     map_smul' := fun r lam ↦ by
       rw [RingHom.id_apply, Complex.real_smul, mul_smul]
       exact ((tupleToEuclidean n d).restrictScalars ℝ).map_smul r (lam • B) } :
      ℂ →ₗ[ℝ] TupleEuclid n d).toContinuousLinearMap

private lemma adjoint_smulTupleCLM_apply {n d : ℕ} (B C : MatrixTuple n d) :
    ContinuousLinearMap.adjoint (smulTupleCLM B) (tupleToEuclidean n d C) =
      ∑ k : Fin d, star (((C k)ᴴ * B k).trace) := by
  refine ext_inner_left ℝ fun lam ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (tupleToEuclidean n d C)]
  change ⟪tupleToEuclidean n d C, tupleToEuclidean n d (lam • B)⟫_ℝ = _
  rw [tupleToEuclidean_real_inner, real_inner_matrixTuple_eq_sum_re_trace, real_inner_eq_re_inner,
    RCLike.inner_apply', starRingEnd_apply, Finset.mul_sum, RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← star_mul, Complex.star_def, Complex.conj_re, mul_comm]

/-- **Theorem 1.2** (`arXiv:2201.03055v2`, Theorem 1.2, `\label{100000}`): for `n ≥ 1` and
`A, B : MatrixTuple n d`, `IsJointNumericalRadiusOrthogonal A B` holds if and only if there exist
`h ≥ 1` active unit vectors `x_1, ..., x_h ∈ jointNumericalRadiusActiveSet A` and positive weights
`t_1, ..., t_h > 0` summing to `1` such that
`∑_{k=1}^d ∑_{i=1}^h t_i conj ⟪x_i, A_k x_i⟫ ⟪x_i, B_k x_i⟫ = 0`. -/
theorem isJointNumericalRadiusOrthogonal_iff {n d : ℕ} [NeZero n] (A B : MatrixTuple n d) :
    IsJointNumericalRadiusOrthogonal A B ↔
      ∃ (h : ℕ) (x : Fin h → EuclideanSpace ℂ (Fin n)) (t : Fin h → ℝ),
        1 ≤ h ∧ (∀ i : Fin h, x i ∈ jointNumericalRadiusActiveSet A) ∧
          (∀ i : Fin h, 0 < t i) ∧ (∑ i : Fin h, t i) = 1 ∧
          ∑ k : Fin d, ∑ i : Fin h,
            (t i : ℂ) * star ⟪x i, (A k).toEuclideanLin (x i)⟫_ℂ *
              ⟪x i, (B k).toEuclideanLin (x i)⟫_ℂ = 0 := by
  by_cases hA : A = 0
  · subst hA
    constructor
    · intro _
      refine ⟨1, fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ 1, le_rfl, ?_, ?_, ?_, ?_⟩
      · intro _; simp [PiLp.norm_single]
      · intro _; exact zero_lt_one
      · simp
      · simp
    · intro _ lam
      simp [jointNumericalRadius_nonneg]
  · have hω_pos : 0 < jointNumericalRadius A := jointNumericalRadius_pos_of_ne_zero hA
    have hω_c : (jointNumericalRadius A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω_pos.ne'
    let e := tupleToEuclidean n d
    let S₁ := smulTupleCLM B
    let fE : TupleEuclid n d → ℝ := fun u ↦ jointNumericalRadius (e.symm u)
    have hfE : ConvexOn ℝ Set.univ fE :=
      (convexOn_jointNumericalRadius (n := n) (d := d)).comp_linearMap
        ((e.symm.restrictScalars ℝ).toLinearMap)
    have hS₁_apply (lam : ℂ) : e.symm (S₁ lam + e A) = A + lam • B := by
      change e.symm (e (lam • B) + e A) = _
      rw [← map_add, e.symm_apply_apply, add_comm]
    have hmin_iff :
        IsJointNumericalRadiusOrthogonal A B ↔
          (0 : ℂ) ∈
            TauCeti.subdifferential (innerₗ ℂ) (fun lam ↦ (fE (S₁ lam + e A) : EReal)) 0 := by
      rw [isJointNumericalRadiusOrthogonal_def, TauCeti.mem_subdifferential_coe_iff]
      refine ⟨fun h lam ↦ ?_, fun h lam ↦ ?_⟩
      · dsimp only [fE]
        rw [hS₁_apply 0, hS₁_apply lam, sub_zero, innerₗ_apply_apply, inner_zero_right, add_zero,
          zero_smul, add_zero]
        exact h lam
      · have hlam := h lam
        dsimp only [fE] at hlam
        rwa [hS₁_apply 0, hS₁_apply lam, sub_zero, innerₗ_apply_apply, inner_zero_right, add_zero,
          zero_smul, add_zero] at hlam
    let φ : EuclideanSpace ℂ (Fin n) → ℂ :=
      fun x ↦ (jointNumericalRadius A : ℂ)⁻¹ *
        ∑ k : Fin d, ⟪x, (A k).toEuclideanLin x⟫_ℂ * star ⟪x, (B k).toEuclideanLin x⟫_ℂ
    have hadj_atom : ∀ x : EuclideanSpace ℂ (Fin n),
        ContinuousLinearMap.adjoint S₁ (e (jointNumericalRadiusSubgradAtom A x)) = φ x := by
      intro x
      rw [adjoint_smulTupleCLM_apply]
      dsimp only [φ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change star ((((jointNumericalRadius A : ℂ)⁻¹ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) •
        rankOneSelf x)ᴴ * B k).trace = _
      rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
        trace_rankOneSelf_conjTranspose_mul]
      simp only [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        starRingEnd_self_apply]
      ring
    have hsub_eq :
        TauCeti.subdifferential (innerₗ (TupleEuclid n d)) (fun u ↦ (fE u : EReal)) (e A) =
          e '' tupleSubdifferential jointNumericalRadius A := by
      ext u
      conv_lhs => rw [← e.apply_symm_apply u]
      rw [← mem_tupleSubdifferential_iff_mem_euclidean]
      simp only [e, Set.mem_image]
      exact ⟨fun h ↦ ⟨(tupleToEuclidean n d).symm u, h, (tupleToEuclidean n d).apply_symm_apply u⟩,
        fun ⟨C, hC, hCu⟩ ↦ by
          have hCeq : C = (tupleToEuclidean n d).symm u :=
            (tupleToEuclidean n d).eq_symm_apply.2 hCu
          subst hCeq
          simpa only [(tupleToEuclidean n d).symm_apply_apply] using hC⟩
    have hzero_hull :
        (0 : ℂ) ∈
            TauCeti.subdifferential (innerₗ ℂ) (fun lam ↦ (fE (S₁ lam + e A) : EReal)) 0 ↔
          (0 : ℂ) ∈ convexHull ℝ (φ '' jointNumericalRadiusActiveSet A) := by
      rw [subdifferential_innerₗ_comp_affine_eq S₁ (e A) hfE 0, map_zero, zero_add, hsub_eq,
        tupleSubdifferential_jointNumericalRadius_eq_convexHull hA]
      have himg :
          ContinuousLinearMap.adjoint S₁ ''
              (e '' convexHull ℝ
                (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A)) =
            convexHull ℝ (φ '' jointNumericalRadiusActiveSet A) := by
        rw [← Set.image_comp]
        have hcomp :
            ((ContinuousLinearMap.adjoint S₁).toLinearMap ∘ₗ
              (e.restrictScalars ℝ).toLinearMap) ''
                convexHull ℝ
                  (jointNumericalRadiusSubgradAtom A '' jointNumericalRadiusActiveSet A) =
              convexHull ℝ (φ '' jointNumericalRadiusActiveSet A) := by
          rw [LinearMap.image_convexHull, ← Set.image_comp]
          congr 1
          exact Set.image_congr fun x _ ↦ hadj_atom x
        exact hcomp
      rw [himg]
    rw [hmin_iff, hzero_hull]
    constructor
    · intro h0
      classical
      rw [mem_convexHull_iff_exists_fintype] at h0
      obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hz_comb⟩ := h0
      let S : Finset ι := Finset.univ.filter (fun i ↦ 0 < w i)
      have hS_ne : S.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hw0 : ∀ i : ι, w i = 0 := fun i ↦ by
          have hiS : i ∉ S := hne ▸ Finset.notMem_empty i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
          exact le_antisymm hiS (hw_nonneg i)
        simp [hw0] at hw_sum
      let eqv : Fin S.card ≃ S := S.equivFin.symm
      choose x_of hx_act hx_eq using fun i : ι ↦ hz_mem i
      refine ⟨S.card, fun j ↦ x_of (eqv j).1, fun j ↦ w (eqv j).1,
        Finset.card_pos.2 hS_ne, fun j ↦ hx_act (eqv j).1,
        fun j ↦ (Finset.mem_filter.1 (eqv j).2).2, ?_, ?_⟩
      · calc
          ∑ j : Fin S.card, w (eqv j).1 = ∑ p : S, w p.1 :=
            Equiv.sum_comp eqv (fun p : S ↦ w p.1)
          _ = ∑ i ∈ S, w i := Finset.sum_coe_sort S w
          _ = ∑ i ∈ Finset.univ, w i :=
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              exact le_antisymm hi (hw_nonneg i)
          _ = 1 := hw_sum
      · have hsum_j : ∑ j : Fin S.card, (w (eqv j).1 : ℂ) * φ (x_of (eqv j).1) = 0 := by
          have hsumS : ∑ p : S, w p.1 • z p.1 = ∑ i ∈ S, w i • z i :=
            Finset.sum_coe_sort S (fun i ↦ w i • z i)
          have hsumU : ∑ i ∈ S, w i • z i = ∑ i ∈ Finset.univ, w i • z i :=
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              rw [le_antisymm hi (hw_nonneg i), zero_smul]
          have hcomp := Equiv.sum_comp eqv (fun p : S ↦ w p.1 • z p.1)
          have hterm_eq : ∀ j : Fin S.card,
              (w (eqv j).1 : ℂ) * φ (x_of (eqv j).1) = w (eqv j).1 • z (eqv j).1 := fun j ↦ by
            rw [hx_eq (eqv j).1, Complex.real_smul]
          simp_rw [hterm_eq]
          rw [hcomp, hsumS, hsumU, hz_comb]
        have hstar_sum := congr_arg star hsum_j
        simp only [map_sum, map_zero, φ, Finset.mul_sum, Complex.star_def, map_mul, map_inv₀,
          Complex.conj_ofReal, starRingEnd_self_apply] at hstar_sum
        rw [Finset.sum_comm] at hstar_sum
        have hfactor :
            ((jointNumericalRadius A : ℂ)⁻¹) *
              ∑ k : Fin d, ∑ j : Fin S.card,
                (w (eqv j).1 : ℂ) * star ⟪x_of (eqv j).1, (A k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ *
                  ⟪x_of (eqv j).1, (B k).toEuclideanLin (x_of (eqv j).1)⟫_ℂ = 0 := by
          rw [Finset.mul_sum]
          convert hstar_sum using 2 with k _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Complex.star_def]
          ring
        exact (mul_eq_zero.1 hfactor).resolve_left (inv_ne_zero hω_c)
    · rintro ⟨h, x, t, _, hx_act, ht_pos, ht_sum, horth⟩
      have hcomb : ∑ i : Fin h, t i • φ (x i) = 0 := by
        have hstar := congr_arg star horth
        simp only [map_sum, map_zero, Complex.star_def, map_mul, Complex.conj_ofReal,
          starRingEnd_self_apply] at hstar
        rw [Finset.sum_comm] at hstar
        have hmul := congr_arg (fun z : ℂ ↦ (jointNumericalRadius A : ℂ)⁻¹ * z) hstar
        simp only [mul_zero, Finset.mul_sum] at hmul
        convert hmul using 2 with i _
        simp only [Complex.real_smul, φ, Finset.mul_sum, Complex.star_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (φ '' jointNumericalRadiusActiveSet A)).sum_mem
        (fun i _ ↦ (ht_pos i).le) ht_sum
        (fun i _ ↦ subset_convexHull ℝ _ ⟨x i, hx_act i, rfl⟩)

end BirkhoffJamesAndTheorem1_2

/-! ### Remark 2: Norm Parallelism in the Joint Numerical Radius -/

section Remark2

/-- Norm parallelism in `(MatrixTuple n d, jointNumericalRadius)`: there exists `λ : ℂ` with
`‖λ‖ = 1` such that `ω(A + λ • B) = ω(A) + ω(B)`. -/
def IsJointNumericalRadiusParallel {n d : ℕ} (A B : MatrixTuple n d) : Prop :=
  ∃ lam : ℂ, ‖lam‖ = 1 ∧
    jointNumericalRadius (A + lam • B) = jointNumericalRadius A + jointNumericalRadius B

/-- Unfolding lemma for `IsJointNumericalRadiusParallel`. -/
theorem isJointNumericalRadiusParallel_def {n d : ℕ} (A B : MatrixTuple n d) :
    IsJointNumericalRadiusParallel A B ↔
      ∃ lam : ℂ, ‖lam‖ = 1 ∧
        jointNumericalRadius (A + lam • B) = jointNumericalRadius A + jointNumericalRadius B :=
  Iff.rfl

private def quadFormTuple' {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ ⟪x, (A k).toEuclideanLin x⟫_ℂ)

private lemma norm_quadFormTuple' {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖quadFormTuple' A x‖ = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [quadFormTuple']

private lemma quadFormTuple'_add_smul {n d : ℕ} (A B : MatrixTuple n d) (lam : ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    quadFormTuple' (A + lam • B) x = quadFormTuple' A x + lam • quadFormTuple' B x := by
  ext k
  simp [quadFormTuple', inner_add_right, inner_smul_right]

private lemma inner_quadFormTuple' {n d : ℕ} (A B : MatrixTuple n d) (lam : ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ⟪quadFormTuple' A x, lam • quadFormTuple' B x⟫_ℂ =
      lam *
        star (∑ k : Fin d, star ⟪x, (B k).toEuclideanLin x⟫_ℂ * ⟪x, (A k).toEuclideanLin x⟫_ℂ) := by
  rw [PiLp.inner_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [quadFormTuple', PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply',
    starRingEnd_apply, star_mul, star_star]
  ring

/-- **Remark 2** (`arXiv:2201.03055v2`, Section 3, Remark 2): for `n ≥ 1` and
`A, B : MatrixTuple n d`, `A` is norm parallel to `B` in `(M_n(ℂ)^d, ω)` if and only if there
exists a unit vector `x ∈ ℂⁿ` such that
`‖∑ k, conj ⟪x, B_k x⟫ ⟪x, A_k x⟫‖ = ω(A) * ω(B)`. -/
theorem isJointNumericalRadiusParallel_iff {n d : ℕ} [NeZero n] (A B : MatrixTuple n d) :
    IsJointNumericalRadiusParallel A B ↔
      ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
        ‖∑ k : Fin d, star ⟪x, (B k).toEuclideanLin x⟫_ℂ * ⟪x, (A k).toEuclideanLin x⟫_ℂ‖ =
          jointNumericalRadius A * jointNumericalRadius B := by
  constructor
  · rintro ⟨lam, hlam, hpar⟩
    obtain ⟨x, hx, hxEq⟩ := exists_norm_eq_one_jointNumericalRadius_eq (A + lam • B)
    let u := quadFormTuple' A x
    let v := lam • quadFormTuple' B x
    have huv_norm : ‖u + v‖ = jointNumericalRadius A + jointNumericalRadius B := by
      rw [← quadFormTuple'_add_smul, norm_quadFormTuple', hxEq, hpar]
    have hu_le : ‖u‖ ≤ jointNumericalRadius A := by
      rw [norm_quadFormTuple']
      exact (jointNumericalRadius_le_iff (jointNumericalRadius_nonneg A)).1 le_rfl x hx
    have hv_le : ‖v‖ ≤ jointNumericalRadius B := by
      rw [norm_smul, hlam, one_mul, norm_quadFormTuple']
      exact (jointNumericalRadius_le_iff (jointNumericalRadius_nonneg B)).1 le_rfl x hx
    have huv_tri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    have hu_eq : ‖u‖ = jointNumericalRadius A := by linarith
    have hv_eq : ‖v‖ = jointNumericalRadius B := by linarith
    have hre_eq : (⟪u, v⟫_ℂ).re = ‖u‖ * ‖v‖ := by
      have hre_uv : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
      rw [← hre_uv]
      have h2 : (2 : ℝ) * ⟪u, v⟫_ℝ = (2 : ℝ) * (‖u‖ * ‖v‖) := by
        have hnsq := norm_add_sq_real u v
        rw [huv_norm, ← hu_eq, ← hv_eq, add_sq] at hnsq
        linarith
      exact mul_left_cancel₀ two_ne_zero h2
    have hinner_norm : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ :=
      le_antisymm (norm_inner_le_norm u v) (hre_eq ▸ Complex.re_le_norm _)
    refine ⟨x, hx, ?_⟩
    rw [inner_quadFormTuple', norm_mul, hlam, one_mul, norm_star, hu_eq, hv_eq] at hinner_norm
    exact hinner_norm
  · rintro ⟨x, hx, hcs⟩
    let z : ℂ := ∑ k : Fin d, star ⟪x, (B k).toEuclideanLin x⟫_ℂ * ⟪x, (A k).toEuclideanLin x⟫_ℂ
    by_cases hz : z = 0
    · refine ⟨1, norm_one, ?_⟩
      have hprod0 : jointNumericalRadius A * jointNumericalRadius B = 0 := by
        have hz' : ∑ k : Fin d, star ⟪x, (B k).toEuclideanLin x⟫_ℂ * ⟪x, (A k).toEuclideanLin x⟫_ℂ =
            0 := hz
        rw [← hcs, hz', norm_zero]
      rcases mul_eq_zero.1 hprod0 with hA0 | hB0
      · have hA : A = 0 := (jointNumericalRadius_eq_zero_iff A).1 hA0
        simp [hA]
      · have hB : B = 0 := (jointNumericalRadius_eq_zero_iff B).1 hB0
        simp [hB]
    · let lam : ℂ := z / (‖z‖ : ℂ)
      have hzn_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hlam_norm : ‖lam‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzn_pos,
          div_self hzn_pos.ne']
      let u := quadFormTuple' A x
      let v := lam • quadFormTuple' B x
      have hinner_uv : ⟪u, v⟫_ℂ = ((jointNumericalRadius A * jointNumericalRadius B : ℝ) : ℂ) := by
        rw [inner_quadFormTuple']
        have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hzn_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hzn_pos.ne'
        have hlam_mul :
            lam * star z = ((jointNumericalRadius A * jointNumericalRadius B : ℝ) : ℂ) := by
          calc
            (z / (‖z‖ : ℂ)) * star z = (z * star z) / (‖z‖ : ℂ) := by ring
            _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [hzz]
            _ = (‖z‖ : ℂ) := by rw [Complex.ofReal_pow]; field_simp [hzn_c]
            _ = ((jointNumericalRadius A * jointNumericalRadius B : ℝ) : ℂ) := by rw [hcs]
        exact hlam_mul
      have hu_le : ‖u‖ ≤ jointNumericalRadius A := by
        rw [norm_quadFormTuple']
        exact (jointNumericalRadius_le_iff (jointNumericalRadius_nonneg A)).1 le_rfl x hx
      have hv_le : ‖v‖ ≤ jointNumericalRadius B := by
        rw [norm_smul, hlam_norm, one_mul, norm_quadFormTuple']
        exact (jointNumericalRadius_le_iff (jointNumericalRadius_nonneg B)).1 le_rfl x hx
      have hprod_le : jointNumericalRadius A * jointNumericalRadius B ≤ ‖u‖ * ‖v‖ := by
        calc
          jointNumericalRadius A * jointNumericalRadius B = ‖⟪u, v⟫_ℂ‖ := by
            rw [hinner_uv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (jointNumericalRadius_nonneg A)
                (jointNumericalRadius_nonneg B))]
          _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
      have hωA_pos : 0 < jointNumericalRadius A := by
        have hprod_pos : 0 < jointNumericalRadius A * jointNumericalRadius B := hcs ▸ hzn_pos
        exact pos_of_mul_pos_left hprod_pos (jointNumericalRadius_nonneg B)
      have hωB_pos : 0 < jointNumericalRadius B := by
        have hprod_pos : 0 < jointNumericalRadius A * jointNumericalRadius B := hcs ▸ hzn_pos
        exact pos_of_mul_pos_right hprod_pos (jointNumericalRadius_nonneg A)
      have hu_eq : ‖u‖ = jointNumericalRadius A := by
        refine le_antisymm hu_le ?_
        nlinarith [norm_nonneg u, norm_nonneg v]
      have hv_eq : ‖v‖ = jointNumericalRadius B := by
        refine le_antisymm hv_le ?_
        nlinarith [norm_nonneg u, norm_nonneg v]
      have huv_sq : ‖u + v‖ ^ 2 = (jointNumericalRadius A + jointNumericalRadius B) ^ 2 := by
        have hre_uv : ⟪u, v⟫_ℝ = jointNumericalRadius A * jointNumericalRadius B := by
          have hre_eq : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
            rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
          rw [hre_eq, hinner_uv, Complex.ofReal_re]
        rw [norm_add_sq_real, hre_uv, hu_eq, hv_eq]
        ring
      have huv_eq : ‖u + v‖ = jointNumericalRadius A + jointNumericalRadius B := by
        have hnonneg : 0 ≤ jointNumericalRadius A + jointNumericalRadius B :=
          add_nonneg (jointNumericalRadius_nonneg A) (jointNumericalRadius_nonneg B)
        exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).1 huv_sq
      refine ⟨lam, hlam_norm, le_antisymm ?_ ?_⟩
      · calc
          jointNumericalRadius (A + lam • B) ≤
              jointNumericalRadius A + jointNumericalRadius (lam • B) :=
            jointNumericalRadius_add_le A (lam • B)
          _ = jointNumericalRadius A + jointNumericalRadius B := by
            rw [jointNumericalRadius_smul, hlam_norm, one_mul]
      · calc
          jointNumericalRadius A + jointNumericalRadius B = ‖u + v‖ := huv_eq.symm
          _ = Real.sqrt (∑ k : Fin d, ‖⟪x, ((A + lam • B) k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
                rw [← quadFormTuple'_add_smul, norm_quadFormTuple']
          _ ≤ jointNumericalRadius (A + lam • B) :=
                (jointNumericalRadius_le_iff (jointNumericalRadius_nonneg _)).1 le_rfl x hx

end Remark2

/-! ### Directional-Derivative Sanity Check and Nontrivial Witness -/

section CounterexampleAndWitness

/-- Sanity check for eq. (1.1) (`\label{chap5:7898}`) of `arXiv:2201.03055v2`: the right-hand
directional derivative formula genuinely requires pairing `Cᴴ` with the direction `B`
(`Re trace(Cᴴ * B)`) rather than the base point `A` (`Re trace(Cᴴ * A)`). Indeed, for the
Frobenius norm `f(X) = ‖X‖` on `Matrix (Fin 1) (Fin 1) ℂ`, `A = 1`, and `B = 0`, the right
directional derivative is `0` whereas `sSup { Re trace(Cᴴ * A) : C ∈ ∂f(A) } = 1 ≠ 0`. -/
theorem eq_one_one_right_deriv_rhs_counterexample :
    ConvexOn ℝ Set.univ (fun X : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖X‖) ∧
      Filter.Tendsto
        (fun t : ℝ ↦
          (‖(1 : Matrix (Fin 1) (Fin 1) ℂ) + t • (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ -
            ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      sSup ((fun C : Matrix (Fin 1) (Fin 1) ℂ ↦
          ((Cᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace).re) ''
        matrixSubdifferential (fun X : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖X‖) 1) = 1 ∧
      (0 : ℝ) ≠ 1 := by
  have hnorm_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    have hsq : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2 = 1 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp
    nlinarith [norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℂ)]
  have hnorm_eq (M : Matrix (Fin 1) (Fin 1) ℂ) : ‖M‖ = ‖M 0 0‖ := by
    have hsq : ‖M‖ ^ 2 = ‖M 0 0‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp [Complex.normSq_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have himg_eq :
      ((fun C : Matrix (Fin 1) (Fin 1) ℂ ↦
          ((Cᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace).re) ''
        matrixSubdifferential (fun X : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖X‖) 1) = {(1 : ℝ)} := by
    ext r
    simp only [Set.mem_image, mem_matrixSubdifferential_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨C, hC, rfl⟩
      have h0 := hC 0
      have h2 := hC ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      rw [hnorm_one, hnorm_eq 0, Matrix.zero_apply, norm_zero, zero_sub, Matrix.conjTranspose_neg,
        Matrix.conjTranspose_one, neg_mul, one_mul, Matrix.trace_neg, Complex.neg_re,
        Matrix.trace_fin_one] at h0
      rw [hnorm_one, hnorm_eq ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)),
        Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_one, mul_one,
        show (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 = 1 by module,
        Matrix.conjTranspose_one, one_mul, Matrix.trace_fin_one] at h2
      rw [Matrix.mul_one, Matrix.trace_fin_one, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.conj_re]
      linarith
    · rintro rfl
      refine ⟨1, fun M ↦ ?_, by simp⟩
      rw [hnorm_one, hnorm_eq M, Matrix.mul_one, Matrix.trace_fin_one,
        Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        star_sub, star_one, Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      linarith [Complex.re_le_norm (M 0 0)]
  refine ⟨convexOn_norm convex_univ, ?_, ?_, zero_ne_one⟩
  · have hzero : (fun t : ℝ ↦
        (‖(1 : Matrix (Fin 1) (Fin 1) ℂ) + t • (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ -
          ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖) / t) = fun _ ↦ 0 := by
      ext t; simp
    rw [hzero]
    exact tendsto_const_nhds
  · rw [himg_eq, csSup_singleton]

/-- Nontrivial witness on non-degenerate `n = 2, d = 2` matrices (`A ≠ 0`, `B ≠ 0`):
for `A = (diag(1, 0), diag(0, 1))` and `B = (diag(1, 0), diag(0, -1))`, `A` is Birkhoff–James
orthogonal to `B` in `jointNumericalRadius` via `h = 2` distinct active unit vectors `e₀, e₁`. -/
theorem exists_nontrivial_jointNumericalRadiusOrthogonal :
    ∃ (A B : MatrixTuple 2 2) (x : Fin 2 → EuclideanSpace ℂ (Fin 2)) (t : Fin 2 → ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ x 0 ≠ x 1 ∧
        (∀ i : Fin 2, x i ∈ jointNumericalRadiusActiveSet A) ∧
        (∀ i : Fin 2, 0 < t i) ∧ (∑ i : Fin 2, t i) = 1 ∧
        IsJointNumericalRadiusOrthogonal A B := by
  let A₀ : MatrixTuple 2 2 :=
    WithLp.toLp 2 ![!![(1 : ℂ), 0; 0, 0], !![(0 : ℂ), 0; 0, 1]]
  let B₀ : MatrixTuple 2 2 :=
    WithLp.toLp 2 ![!![(1 : ℂ), 0; 0, 0], !![(0 : ℂ), 0; 0, -1]]
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hA_ne : A₀ ≠ 0 := by
    intro h0
    have h00 : (A₀ 0) 0 0 = 0 := by simp [h0]
    simp [A₀] at h00
  have hB_ne : B₀ ≠ 0 := by
    intro h0
    have h00 : (B₀ 0) 0 0 = 0 := by simp [h0]
    simp [B₀] at h00
  have he_ne : e₀ ≠ e₁ := by
    intro heq
    have h0 : e₀.ofLp 0 = e₁.ofLp 0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) heq
    simp [e₀, e₁] at h0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hinner_A0 : ∀ y : EuclideanSpace ℂ (Fin 2),
      ⟪y, (A₀ 0).toEuclideanLin y⟫_ℂ = star (y.ofLp 0) * y.ofLp 0 := by
    intro y
    simp [A₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hinner_A1 : ∀ y : EuclideanSpace ℂ (Fin 2),
      ⟪y, (A₀ 1).toEuclideanLin y⟫_ℂ = star (y.ofLp 1) * y.ofLp 1 := by
    intro y
    simp [A₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hinner_B0 : ∀ y : EuclideanSpace ℂ (Fin 2),
      ⟪y, (B₀ 0).toEuclideanLin y⟫_ℂ = star (y.ofLp 0) * y.ofLp 0 := by
    intro y
    simp [B₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hinner_B1 : ∀ y : EuclideanSpace ℂ (Fin 2),
      ⟪y, (B₀ 1).toEuclideanLin y⟫_ℂ = -(star (y.ofLp 1) * y.ofLp 1) := by
    intro y
    simp [B₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hω_le : jointNumericalRadius A₀ ≤ 1 := by
    rw [jointNumericalRadius_le_iff zero_le_one]
    intro y hy
    rw [Real.sqrt_le_one, Fin.sum_univ_two, hinner_A0, hinner_A1]
    have hnorm_sum : ‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 1‖ ^ 2 = 1 := by
      have hsq : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      exact hsq
    have hn0 : ‖star (y.ofLp 0) * y.ofLp 0‖ = ‖y.ofLp 0‖ ^ 2 := by
      rw [norm_mul, norm_star, sq]
    have hn1 : ‖star (y.ofLp 1) * y.ofLp 1‖ = ‖y.ofLp 1‖ ^ 2 := by
      rw [norm_mul, norm_star, sq]
    rw [hn0, hn1]
    nlinarith [sq_nonneg ‖y.ofLp 0‖, sq_nonneg ‖y.ofLp 1‖]
  have hω_ge : 1 ≤ jointNumericalRadius A₀ := by
    have hle := (jointNumericalRadius_le_iff (jointNumericalRadius_nonneg A₀)).1 le_rfl e₀ he₀_norm
    rw [Fin.sum_univ_two, hinner_A0, hinner_A1] at hle
    simpa [e₀] using hle
  have hω_eq : jointNumericalRadius A₀ = 1 := le_antisymm hω_le hω_ge
  have he₀_act : e₀ ∈ jointNumericalRadiusActiveSet A₀ := by
    refine ⟨he₀_norm, ?_⟩
    rw [Fin.sum_univ_two, hinner_A0, hinner_A1, hω_eq]
    simp [e₀]
  have he₁_act : e₁ ∈ jointNumericalRadiusActiveSet A₀ := by
    refine ⟨he₁_norm, ?_⟩
    rw [Fin.sum_univ_two, hinner_A0, hinner_A1, hω_eq]
    simp [e₁]
  refine ⟨A₀, B₀, ![e₀, e₁], ![1 / 2, 1 / 2], hA_ne, hB_ne, he_ne, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · rw [isJointNumericalRadiusOrthogonal_iff]
    refine ⟨2, ![e₀, e₁], ![1 / 2, 1 / 2], by decide, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hinner_A0,
        hinner_A1, hinner_B0, hinner_B1]
      simp [e₀, e₁]

end CounterexampleAndWitness

end Papers.arxiv_2201_03055
end
