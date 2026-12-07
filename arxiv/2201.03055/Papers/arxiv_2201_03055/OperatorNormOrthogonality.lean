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

import Papers.arxiv_2201_03055.SpectralOrthonormal
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Birkhoff–James Orthogonality for the Joint Operator Norm and Hilbert-Space Operators

This module formalizes the joint operator norm orthogonality results of Grover and Singla,
*Subdifferential set of the joint numerical radius of a tuple of matrices* (`arXiv:2201.03055v2`,
`Subdifferential_of_the_joint_numerical_radius.tex`), Section 2 (Theorem 2.1 and the unnumbered
Section 2 Hilbert-space subspace orthogonality result):

1. **Joint operator norm (`jointOpNorm`)**: the operator norm
   `‖A‖ = sup_{‖x‖ = 1} (∑ k, ‖A_k x‖²)^{1/2}` of a `d`-tuple of `n × n` complex matrices,
   together with nonnegativity, absolute homogeneity, subadditivity, convexity, continuity,
   attainment on the unit sphere, definiteness, and its active unit-vector set
   `jointOpNormActiveSet`.
2. **Characterization of Birkhoff–James orthogonality for tuples
   (`forall_jointOpNorm_add_opTupleScalarMul_ge_iff`, Theorem 2.1)**:
   `‖A + λ B‖ ≥ ‖A‖` for all `λ ∈ ℂ^d` if and only if there exist `1 ≤ h ≤ 2d + 1` unit
   vectors `x₁, …, x_h` attaining `‖A‖` and positive weights `t₁, …, t_h > 0` summing to `1`
   such that `∑ i, t_i ⟪A_k x_i, B_k x_i⟫ = 0` for every `1 ≤ k ≤ d`.
3. **Hilbert-space subspace orthogonality with Carathéodory and dimension bounds
   (`exists_orthog_witness_of_finiteDim_normAttaining`, unnumbered Section 2 prose result)**:
   for `A : ℋ →L[ℂ] 𝒦` whose unit-sphere norm-attaining set is the unit sphere of a
   finite-dimensional subspace `ℋ₁` with `‖A|_{ℋ₁ᗮ}‖ < ‖A‖`, Birkhoff–James orthogonality of
   `A` to a finite-dimensional subspace `𝒲 ⊆ ℋ →L[ℂ] 𝒦` is equivalent to the existence of
   `1 ≤ h ≤ min (2 dim(𝒲) + 1) (dim ℋ₁)` orthonormal norm-attaining vectors in `ℋ₁` and positive
   weights summing to `1` satisfying `∑ i, t_i ⟪A x_i, B x_i⟫ = 0` for all `B ∈ 𝒲` (the arbitrary
   subspace `𝒲` case is proved in `HilbertSpaceExtensions.lean`).
4. **Unit-sphere clarification counterexample and nontrivial witness**:
   `normAttainingSet_ne_subspace_closedBall` shows `{x : ‖A x‖ = ‖A‖}` cannot equal the closed
   unit ball of `ℋ₁` when `A ≠ 0` (confirming the unit-sphere hypothesis in the unnumbered
   Section 2 prose result), and `orthog_witness_fin3_nonvacuous` exhibits a nontrivial witness on
   `EuclideanSpace ℂ (Fin 3)`.

## Main declarations

- `Papers.arxiv_2201_03055.jointOpNorm`, `Papers.arxiv_2201_03055.jointOpNormActiveSet`.
- `Papers.arxiv_2201_03055.opTupleScalarMul`,
  `Papers.arxiv_2201_03055.forall_jointOpNorm_add_opTupleScalarMul_ge_iff`.
- `Papers.arxiv_2201_03055.exists_orthog_witness_of_finiteDim_normAttaining`.
- `Papers.arxiv_2201_03055.normAttainingSet_ne_subspace_closedBall`,
  `Papers.arxiv_2201_03055.orthog_witness_fin3_nonvacuous`.

## Source correspondence

- `Subdifferential_of_the_joint_numerical_radius.tex`, Section 2 (Theorem 2.1, eq. (2.8), and the
  unnumbered Section 2 Hilbert-space subspace orthogonality prose result).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2201_03055

/-! ### Joint Operator Norm -/

private def opVecTuple {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) : PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n)) :=
  WithLp.toLp 2 (fun k : Fin d ↦ (A k).toEuclideanLin x)

private lemma norm_opVecTuple {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖opVecTuple A x‖ = Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [opVecTuple]

private lemma opVecTuple_smul {n d : ℕ} (c : ℂ) (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    opVecTuple (c • A) x = c • opVecTuple A x := by
  ext k i
  simp [opVecTuple, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma opVecTuple_add {n d : ℕ} (A B : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    opVecTuple (A + B) x = opVecTuple A x + opVecTuple B x := by
  ext k i
  simp [opVecTuple, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma norm_toEuclideanLin_apply_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    calc
      ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : Fin n, ‖∑ j : Fin n, M i j * x.ofLp j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin n, (∑ j : Fin n, ‖M i j‖ ^ 2) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j ↦ ‖M i j‖) (fun j ↦ ‖x.ofLp j‖)
        have htri : ‖∑ j : Fin n, M i j * x.ofLp j‖ ≤ ∑ j : Fin n, ‖M i j‖ * ‖x.ofLp j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      _ = (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.sum_mul]
      _ = ‖M‖ ^ 2 * ‖x‖ ^ 2 := by
        congr 1
        · rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
          simp [Complex.normSq_eq_norm_sq]
        · rw [EuclideanSpace.norm_sq_eq]
      _ = (‖M‖ * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp hsq

private lemma norm_opVecTuple_le_norm {n d : ℕ} (A : MatrixTuple n d)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    ‖opVecTuple A x‖ ≤ ‖A‖ := by
  have hsq : ‖opVecTuple A x‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    calc
      ‖opVecTuple A x‖ ^ 2 = ∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [opVecTuple]
      _ ≤ ∑ k : Fin d, ‖A k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa [hx] using norm_toEuclideanLin_apply_le_frobenius (A k) x
      _ = ‖A‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg A)).mp hsq

private lemma continuous_opVecTuple {n d : ℕ} (A : MatrixTuple n d) :
    Continuous (opVecTuple A) := by
  have hcoord : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
      fun k : Fin d ↦ (A k).toEuclideanLin x) :=
    continuous_pi fun k ↦ LinearMap.continuous_of_finiteDimensional (A k).toEuclideanLin
  exact (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n))).symm.continuous.comp hcoord

/-- The *joint operator norm* of a `d`-tuple `A = (A₁, …, A_d)` of `n × n` complex matrices,
defined as `sup_{‖x‖ = 1} (∑ k, ‖A_k x‖²)^{1/2}`. -/
@[expose] def jointOpNorm {n d : ℕ} (A : MatrixTuple n d) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
    r = Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2)}

/-- Unfolding lemma for `jointOpNorm`. -/
theorem jointOpNorm_def {n d : ℕ} (A : MatrixTuple n d) :
    jointOpNorm A =
      sSup {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
        r = Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2)} :=
  rfl

private lemma bddAbove_jointOpNorm_set {n d : ℕ} (A : MatrixTuple n d) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      r = Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2)} :=
  ⟨‖A‖, by rintro _ ⟨x, hx, rfl⟩; rw [← norm_opVecTuple]; exact norm_opVecTuple_le_norm A hx⟩

private lemma sqrt_sum_norm_apply_sq_le_jointOpNorm {n d : ℕ} (A : MatrixTuple n d)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) ≤ jointOpNorm A :=
  le_csSup (bddAbove_jointOpNorm_set A) ⟨x, hx, rfl⟩

/-- The joint operator norm is nonnegative. -/
theorem jointOpNorm_nonneg {n d : ℕ} (A : MatrixTuple n d) :
    0 ≤ jointOpNorm A :=
  Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _)

/-- For `0 ≤ c`, `jointOpNorm A ≤ c` iff `(∑ k, ‖A_k x‖²)^{1/2} ≤ c` for all unit vectors `x`. -/
theorem jointOpNorm_le_iff {n d : ℕ} {A : MatrixTuple n d} {c : ℝ} (hc : 0 ≤ c) :
    jointOpNorm A ≤ c ↔
      ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 →
        Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) ≤ c := by
  refine ⟨fun h x hx ↦ (sqrt_sum_norm_apply_sq_le_jointOpNorm A hx).trans h,
    fun h ↦ Real.sSup_le ?_ hc⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- The joint operator norm is bounded above by the `ℓ²` Frobenius norm. -/
theorem jointOpNorm_le_norm {n d : ℕ} (A : MatrixTuple n d) :
    jointOpNorm A ≤ ‖A‖ :=
  (jointOpNorm_le_iff (norm_nonneg A)).mpr fun _ hx ↦
    (norm_opVecTuple A _).symm.trans_le (norm_opVecTuple_le_norm A hx)

/-- The zero matrix tuple has joint operator norm `0`. -/
@[simp]
theorem jointOpNorm_zero {n d : ℕ} :
    jointOpNorm (0 : MatrixTuple n d) = 0 :=
  le_antisymm ((jointOpNorm_le_norm 0).trans (by simp)) (jointOpNorm_nonneg 0)

/-- Complex scalar homogeneity of the joint operator norm:
`jointOpNorm (c • A) = ‖c‖ * jointOpNorm A`. -/
theorem jointOpNorm_smul {n d : ℕ} (c : ℂ) (A : MatrixTuple n d) :
    jointOpNorm (c • A) = ‖c‖ * jointOpNorm A := by
  have hle : ∀ (a : ℂ) (B : MatrixTuple n d),
      jointOpNorm (a • B) ≤ ‖a‖ * jointOpNorm B := by
    intro a B
    rw [jointOpNorm_le_iff (mul_nonneg (norm_nonneg a) (jointOpNorm_nonneg B))]
    intro x hx
    rw [← norm_opVecTuple, opVecTuple_smul, norm_smul, norm_opVecTuple]
    exact mul_le_mul_of_nonneg_left
      (sqrt_sum_norm_apply_sq_le_jointOpNorm B hx) (norm_nonneg a)
  refine le_antisymm (hle c A) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hinv := hle c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Real scalar homogeneity of the joint operator norm:
`jointOpNorm (r • A) = |r| * jointOpNorm A`. -/
theorem jointOpNorm_real_smul {n d : ℕ} (r : ℝ) (A : MatrixTuple n d) :
    jointOpNorm (r • A) = |r| * jointOpNorm A := by
  have hsmul : (r • A : MatrixTuple n d) = (r : ℂ) • A := by
    ext k i j; simp [Complex.real_smul]
  rw [hsmul, jointOpNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Subadditivity (triangle inequality) of the joint operator norm. -/
theorem jointOpNorm_add_le {n d : ℕ} (A B : MatrixTuple n d) :
    jointOpNorm (A + B) ≤ jointOpNorm A + jointOpNorm B := by
  rw [jointOpNorm_le_iff (add_nonneg (jointOpNorm_nonneg A) (jointOpNorm_nonneg B))]
  intro x hx
  rw [← norm_opVecTuple, opVecTuple_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_opVecTuple, norm_opVecTuple]
  exact add_le_add (sqrt_sum_norm_apply_sq_le_jointOpNorm A hx)
    (sqrt_sum_norm_apply_sq_le_jointOpNorm B hx)

/-- The joint operator norm is convex on `MatrixTuple n d`. -/
theorem convexOn_jointOpNorm {n d : ℕ} :
    ConvexOn ℝ Set.univ (jointOpNorm (n := n) (d := d)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc
    jointOpNorm (a • A + b • B) ≤ jointOpNorm (a • A) + jointOpNorm (b • B) :=
      jointOpNorm_add_le _ _
    _ = |a| * jointOpNorm A + |b| * jointOpNorm B := by
      rw [jointOpNorm_real_smul, jointOpNorm_real_smul]
    _ = a * jointOpNorm A + b * jointOpNorm B := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- The joint operator norm is continuous on `MatrixTuple n d`. -/
theorem continuous_jointOpNorm {n d : ℕ} :
    Continuous (jointOpNorm (n := n) (d := d)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun A B ↦ ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have h1 : jointOpNorm A ≤ jointOpNorm B + ‖A - B‖ := by
    calc
      jointOpNorm A = jointOpNorm (B + (A - B)) := by rw [add_sub_cancel]
      _ ≤ jointOpNorm B + jointOpNorm (A - B) := jointOpNorm_add_le _ _
      _ ≤ jointOpNorm B + ‖A - B‖ := by gcongr; exact jointOpNorm_le_norm _
  have h2 : jointOpNorm B ≤ jointOpNorm A + ‖A - B‖ := by
    calc
      jointOpNorm B = jointOpNorm (A + (B - A)) := by rw [add_sub_cancel]
      _ ≤ jointOpNorm A + jointOpNorm (B - A) := jointOpNorm_add_le _ _
      _ ≤ jointOpNorm A + ‖B - A‖ := by gcongr; exact jointOpNorm_le_norm _
      _ = jointOpNorm A + ‖A - B‖ := by rw [norm_sub_rev]
  constructor <;> linarith

/-- When `n ≥ 1`, the supremum defining `jointOpNorm A` is attained at a unit vector `x ∈ ℂⁿ`. -/
theorem exists_norm_eq_one_jointOpNorm_eq {n d : ℕ} [NeZero n]
    (A : MatrixTuple n d) :
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) = jointOpNorm A := by
  let S : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S, PiLp.norm_single]⟩
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hcont : ContinuousOn (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖opVecTuple A x‖) S :=
    (continuous_norm.comp (continuous_opVecTuple A)).continuousOn
  obtain ⟨x, hxS, hxMax⟩ := hS_comp.exists_isMaxOn hS_ne hcont
  have hx : ‖x‖ = 1 := by simpa [S] using hxS
  refine ⟨x, hx, le_antisymm (sqrt_sum_norm_apply_sq_le_jointOpNorm A hx) ?_⟩
  refine (jointOpNorm_le_iff (Real.sqrt_nonneg _)).mpr fun y hy ↦ ?_
  have hyS : y ∈ S := by simpa [S] using hy
  rw [← norm_opVecTuple, ← norm_opVecTuple]
  exact hxMax hyS

/-- `jointOpNorm A = 0` if and only if `A = 0`. -/
@[simp]
theorem jointOpNorm_eq_zero_iff {n d : ℕ} (A : MatrixTuple n d) :
    jointOpNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hA ↦ by simp [hA]⟩
  refine PiLp.ext fun k ↦ ?_
  suffices hlin : (A k).toEuclideanLin = 0 by
    exact Matrix.toEuclideanLin.injective (hlin.trans (map_zero Matrix.toEuclideanLin).symm)
  refine LinearMap.ext fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : EuclideanSpace ℂ (Fin n) := (‖v‖⁻¹ : ℂ) • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hvn]
    have hle : ‖(A k).toEuclideanLin u‖ ≤
        Real.sqrt (∑ j : Fin d, ‖(A j).toEuclideanLin u‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (fun j _ ↦ sq_nonneg ‖(A j).toEuclideanLin u‖) (Finset.mem_univ k))
    have hu0 : (A k).toEuclideanLin u = 0 := norm_le_zero_iff.mp
      (hle.trans ((sqrt_sum_norm_apply_sq_le_jointOpNorm A hu).trans h0.le))
    have hv_eq : v = (‖v‖ : ℂ) • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvn)]
    rw [hv_eq, map_smul, hu0, smul_zero]; simp

/-- The set of unit vectors `x ∈ ℂⁿ` attaining the joint operator norm of `A`. -/
@[expose] def jointOpNormActiveSet {n d : ℕ} (A : MatrixTuple n d) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {x : EuclideanSpace ℂ (Fin n) | ‖x‖ = 1 ∧
    Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) = jointOpNorm A}

/-- Unfolding lemma for `jointOpNormActiveSet`. -/
theorem jointOpNormActiveSet_def {n d : ℕ} (A : MatrixTuple n d) :
    jointOpNormActiveSet A =
      {x : EuclideanSpace ℂ (Fin n) | ‖x‖ = 1 ∧
        Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) = jointOpNorm A} :=
  rfl

/-- Membership in `jointOpNormActiveSet A`. -/
@[simp]
theorem mem_jointOpNormActiveSet_iff {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ jointOpNormActiveSet A ↔
      ‖x‖ = 1 ∧ Real.sqrt (∑ k : Fin d, ‖(A k).toEuclideanLin x‖ ^ 2) = jointOpNorm A :=
  Iff.rfl

/-! ### Carathéodory Positive-Weight Convex Combination Helper -/

private lemma exists_caratheodory_pos_combo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (h0 : (0 : E) ∈ convexHull ℝ S) :
    ∃ (h : ℕ) (y : Fin h → E) (t : Fin h → ℝ),
      1 ≤ h ∧ h ≤ Module.finrank ℝ E + 1 ∧
      (∀ i : Fin h, y i ∈ S) ∧ (∀ i : Fin h, 0 < t i) ∧
      (∑ i : Fin h, t i) = 1 ∧ (∑ i : Fin h, t i • y i) = 0 := by
  rw [convexHull_eq_union] at h0
  simp only [Set.mem_iUnion] at h0
  obtain ⟨s, hsS, hsAff, h0s⟩ := h0
  obtain ⟨w, hw_nonneg, hw_sum, hw_combo⟩ := (Finset.mem_convexHull' (R := ℝ)).mp h0s
  let sPos : Finset E := s.filter (fun z ↦ 0 < w z)
  have hs_le_rank : s.card ≤ Module.finrank ℝ E + 1 := by
    have hcard := hsAff.card_le_finrank_succ
    rw [Fintype.card_coe] at hcard
    exact hcard.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hsPos_ne : sPos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw_zero : ∀ z ∈ s, w z = 0 := by
      intro z hz
      have hnot : ¬ (0 < w z) := fun hpos ↦ by
        have : z ∈ sPos := Finset.mem_filter.mpr ⟨hz, hpos⟩
        rw [hemp] at this
        exact Finset.notMem_empty z this
      exact le_antisymm (le_of_not_gt hnot) (hw_nonneg z hz)
    linarith [Finset.sum_eq_zero hw_zero]
  have hsum_pos : ∑ z ∈ sPos, w z = 1 := by
    rw [← hw_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzs hzn ↦ ?_
    simp only [sPos, Finset.mem_filter, not_and] at hzn
    exact le_antisymm (le_of_not_gt (hzn hzs)) (hw_nonneg z hzs)
  have hcombo_pos : ∑ z ∈ sPos, w z • z = 0 := by
    rw [← hw_combo]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzs hzn ↦ ?_
    simp only [sPos, Finset.mem_filter, not_and] at hzn
    have hwz : w z = 0 := le_antisymm (le_of_not_gt (hzn hzs)) (hw_nonneg z hzs)
    simp [hwz]
  let e : Fin sPos.card ≃ sPos := sPos.equivFin.symm
  refine ⟨sPos.card, fun i ↦ (e i).1, fun i ↦ w (e i).1,
    Finset.card_pos.mpr hsPos_ne, (Finset.card_filter_le _ _).trans hs_le_rank, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ hsS (Finset.mem_filter.mp (e i).2).1
  · exact fun i ↦ (Finset.mem_filter.mp (e i).2).2
  · rw [← hsum_pos]
    exact (Equiv.sum_comp e (fun z : sPos ↦ w z.1)).trans (Finset.sum_coe_sort sPos w)
  · rw [← hcombo_pos]
    exact (Equiv.sum_comp e (fun z : sPos ↦ w z.1 • z.1)).trans
      (Finset.sum_coe_sort sPos (fun z ↦ w z • z))

/-! ### Theorem 2.1: Birkhoff–James Orthogonality for the Joint Operator Norm -/

/-- Componentwise left multiplication of a `d`-tuple of matrices `B = (B₁, …, B_d)` by a
complex weight vector `λ = (λ₁, …, λ_d) ∈ ℂ^d`, yielding `(λ₁ B₁, …, λ_d B_d)`. -/
@[expose] def opTupleScalarMul {n d : ℕ} (lam : EuclideanSpace ℂ (Fin d))
    (B : MatrixTuple n d) : MatrixTuple n d :=
  WithLp.toLp 2 (fun k : Fin d ↦ lam k • B k)

/-- Unfolding lemma for `opTupleScalarMul`. -/
theorem opTupleScalarMul_def {n d : ℕ} (lam : EuclideanSpace ℂ (Fin d))
    (B : MatrixTuple n d) :
    opTupleScalarMul lam B = WithLp.toLp 2 (fun k : Fin d ↦ lam k • B k) :=
  rfl

/-- Componentwise evaluation of `opTupleScalarMul`. -/
@[simp]
theorem opTupleScalarMul_apply {n d : ℕ} (lam : EuclideanSpace ℂ (Fin d))
    (B : MatrixTuple n d) (k : Fin d) :
    opTupleScalarMul lam B k = lam k • B k :=
  rfl

private lemma jointOpNorm_eq_supEnvelope_sphere {n d : ℕ} [NeZero n] [NeZero d]
    (C : MatrixTuple n d) :
    jointOpNorm C =
      Optimization.supEnvelope
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ×ˢ
          Metric.sphere (0 : PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n))) 1)
        (fun p M ↦ (⟪p.2, opVecTuple M p.1⟫_ℂ).re) C := by
  let Y := PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n))
  let J : Set (EuclideanSpace ℂ (Fin n) × Y) :=
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ×ˢ Metric.sphere (0 : Y) 1
  let f : (EuclideanSpace ℂ (Fin n) × Y) → MatrixTuple n d → ℝ :=
    fun p M ↦ (⟪p.2, opVecTuple M p.1⟫_ℂ).re
  have hJ_ne : J.Nonempty := by
    refine ⟨(EuclideanSpace.single 0 1,
      WithLp.toLp 2 (fun k : Fin d ↦ if k = 0 then EuclideanSpace.single 0 1 else 0)), ?_⟩
    simp only [J, Set.mem_prod, mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one, true_and]
    rw [PiLp.norm_eq_of_L2]
    simp [apply_ite norm, PiLp.norm_single]
  have hJ_comp : IsCompact J := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hcont : ∀ M : MatrixTuple n d, ContinuousOn (fun p ↦ f p M) J := fun M ↦
    (Complex.continuous_re.comp
      (continuous_snd.inner ((continuous_opVecTuple M).comp continuous_fst))).continuousOn
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hxEq⟩ := exists_norm_eq_one_jointOpNorm_eq C
    rw [← hxEq, ← norm_opVecTuple]
    by_cases hv0 : opVecTuple C x = 0
    · rw [hv0, norm_zero]
      obtain ⟨p₀, hp₀⟩ := hJ_ne
      by_cases hneg : 0 ≤ f p₀ C
      · exact hneg.trans (Optimization.le_supEnvelope (Φ := f) hJ_comp (hcont C) hp₀)
      · push Not at hneg
        have hp₀' : (p₀.1, -p₀.2) ∈ J := by simpa [J] using hp₀
        have hpos : 0 ≤ f (p₀.1, -p₀.2) C := by
          dsimp only [f] at hneg ⊢; rw [inner_neg_left, Complex.neg_re]; linarith
        exact hpos.trans (Optimization.le_supEnvelope (Φ := f) hJ_comp (hcont C) hp₀')
    · have hvn : ‖opVecTuple C x‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      let y : Y := (‖opVecTuple C x‖⁻¹ : ℂ) • opVecTuple C x
      have hy : ‖y‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ hvn]
      have hxyJ : (x, y) ∈ J := by simp [J, hx, hy]
      have hval : f (x, y) C = ‖opVecTuple C x‖ := by
        dsimp only [f]
        rw [inner_smul_left, starRingEnd_apply, star_inv₀, Complex.star_def,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        norm_cast
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hvn, one_mul]
      rw [← hval]
      exact Optimization.le_supEnvelope (Φ := f) hJ_comp (hcont C) hxyJ
  · rw [Optimization.supEnvelope_le_iff (Φ := f) hJ_ne hJ_comp (hcont C)]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_sphere_zero_iff_norm] at hx hy
    dsimp only [f]
    calc
      (⟪y, opVecTuple C x⟫_ℂ).re ≤ ‖⟪y, opVecTuple C x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖opVecTuple C x‖ := norm_inner_le_norm y (opVecTuple C x)
      _ = Real.sqrt (∑ k : Fin d, ‖(C k).toEuclideanLin x‖ ^ 2) := by
        rw [hy, one_mul, norm_opVecTuple]
      _ ≤ jointOpNorm C := sqrt_sum_norm_apply_sq_le_jointOpNorm C hx

/-- **Theorem 2.1 (eq. (2.8))** of Grover–Singla
(`arXiv:2201.03055v2`): for `A, B ∈ MatrixTuple n d` with `n ≥ 1`, `‖A + λ B‖ ≥ ‖A‖` for all
`λ ∈ ℂ^d` if and only if there exist `1 ≤ h ≤ 2d + 1` unit vectors `x₁, …, x_h` attaining the
joint operator norm of `A` and positive scalars `t₁, …, t_h > 0` with `∑ i, t_i = 1` such that
`∑ i, t_i ⟪A_k x_i, B_k x_i⟫ = 0` for all `k`. -/
theorem forall_jointOpNorm_add_opTupleScalarMul_ge_iff {n d : ℕ} [NeZero n]
    (A B : MatrixTuple n d) :
    (∀ lam : EuclideanSpace ℂ (Fin d), jointOpNorm A ≤ jointOpNorm (A + opTupleScalarMul lam B)) ↔
      ∃ (h : ℕ) (x : Fin h → EuclideanSpace ℂ (Fin n)) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ 2 * d + 1 ∧
        (∀ i : Fin h, x i ∈ jointOpNormActiveSet A) ∧
        (∀ i : Fin h, 0 < t i) ∧
        (∑ i : Fin h, t i) = 1 ∧
        ∀ k : Fin d, ∑ i : Fin h,
          (t i : ℂ) * ⟪(A k).toEuclideanLin (x i), (B k).toEuclideanLin (x i)⟫_ℂ = 0 := by
  constructor
  · intro hmin
    by_cases hA0 : A = 0
    · refine ⟨1, fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ 1, le_rfl, by omega,
        fun _ ↦ by simp [hA0, PiLp.norm_single], fun _ ↦ zero_lt_one, by simp,
        fun k ↦ by simp [hA0]⟩
    · have hd0 : d ≠ 0 := by
        intro hd; apply hA0; refine PiLp.ext fun k ↦ ?_; have hk : k.1 < d := k.2; omega
      have : NeZero d := ⟨hd0⟩
      have hA_pos : 0 < jointOpNorm A :=
        lt_of_le_of_ne (jointOpNorm_nonneg A) (Ne.symm (mt (jointOpNorm_eq_zero_iff A).mp hA0))
      let Y := PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n))
      let J : Set (EuclideanSpace ℂ (Fin n) × Y) :=
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ×ˢ Metric.sphere (0 : Y) 1
      have hJ_ne : J.Nonempty := by
        refine ⟨(EuclideanSpace.single 0 1,
          WithLp.toLp 2 (fun k : Fin d ↦ if k = 0 then EuclideanSpace.single 0 1 else 0)), ?_⟩
        simp only [J, Set.mem_prod, mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one, true_and]
        rw [PiLp.norm_eq_of_L2]
        simp [apply_ite norm, PiLp.norm_single]
      have hJ_comp : IsCompact J := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
      let g : (EuclideanSpace ℂ (Fin n) × Y) → EuclideanSpace ℂ (Fin d) → ℝ :=
        fun p lam ↦ (⟪p.2, opVecTuple (A + opTupleScalarMul lam B) p.1⟫_ℂ).re
      let gradVec : (EuclideanSpace ℂ (Fin n) × Y) → EuclideanSpace ℂ (Fin d) :=
        fun p ↦ WithLp.toLp 2 (fun k : Fin d ↦ ⟪(B k).toEuclideanLin p.1, p.2 k⟫_ℂ)
      have hg_affine (p : EuclideanSpace ℂ (Fin n) × Y) (lam : EuclideanSpace ℂ (Fin d)) :
          g p lam = g p 0 + ⟪gradVec p, lam⟫_ℝ := by
        have hadd : opVecTuple (A + opTupleScalarMul lam B) p.1 =
            opVecTuple A p.1 + opVecTuple (opTupleScalarMul lam B) p.1 :=
          opVecTuple_add A (opTupleScalarMul lam B) p.1
        have h0 : A + opTupleScalarMul (0 : EuclideanSpace ℂ (Fin d)) B = A := by
          ext k i j; simp
        simp only [g, hadd, h0, inner_add_right, Complex.add_re]
        congr 1
        rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [gradVec, opVecTuple, opTupleScalarMul_apply, map_smul, LinearMap.smul_apply,
          inner_smul_right]
        rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, RCLike.inner_apply' (𝕜 := ℂ),
          inner_conj_symm, mul_comm]
      have hconv : ∀ p ∈ J, ConvexOn ℝ Set.univ (g p) := fun p _ ↦
        ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by
          rw [hg_affine p (a • u + b • v), hg_affine p u, hg_affine p v, inner_add_right,
            real_inner_smul_right, real_inner_smul_right]
          simp only [smul_eq_mul]
          have hid : g p 0 + (a * ⟪gradVec p, u⟫_ℝ + b * ⟪gradVec p, v⟫_ℝ) =
              (a + b) * g p 0 + (a * ⟪gradVec p, u⟫_ℝ + b * ⟪gradVec p, v⟫_ℝ) := by
            rw [hab, one_mul]
          linarith⟩
      have hcont : ∀ lam : EuclideanSpace ℂ (Fin d), ContinuousOn (fun p ↦ g p lam) J :=
        fun lam ↦
          (Complex.continuous_re.comp
            (continuous_snd.inner
              ((continuous_opVecTuple (A + opTupleScalarMul lam B)).comp
                continuous_fst))).continuousOn
      have hsup_eq (lam : EuclideanSpace ℂ (Fin d)) :
          Optimization.supEnvelope J g lam = jointOpNorm (A + opTupleScalarMul lam B) :=
        (jointOpNorm_eq_supEnvelope_sphere (A + opTupleScalarMul lam B)).symm
      have hsup0 : Optimization.supEnvelope J g 0 = jointOpNorm A := by
        rw [hsup_eq 0]; congr 1; ext k i j; simp
      have h0_sub : (0 : EuclideanSpace ℂ (Fin d)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin d)))
            (fun lam ↦ (Optimization.supEnvelope J g lam : EReal)) 0 := by
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro lam
        rw [hsup0, hsup_eq lam, innerₗ_apply_apply, inner_zero_right, add_zero]
        exact hmin lam
      rw [subdifferential_innerₗ_sup_compact_continuous_eq_convexHull hJ_ne hJ_comp hconv hcont 0]
        at h0_sub
      let S : Set (EuclideanSpace ℂ (Fin d)) :=
        {WithLp.toLp 2 (fun k : Fin d ↦
          ⟪(A k).toEuclideanLin x, (B k).toEuclideanLin x⟫_ℂ) | x ∈ jointOpNormActiveSet A}
      have h0_mem_S : (0 : EuclideanSpace ℂ (Fin d)) ∈ convexHull ℝ S := by
        let Lscale : EuclideanSpace ℂ (Fin d) →ₗ[ℝ] EuclideanSpace ℂ (Fin d) :=
          { toFun := fun v ↦ WithLp.toLp 2 (fun k : Fin d ↦ (jointOpNorm A : ℂ) * star (v k))
            map_add' := fun u v ↦ by ext k; simp [mul_add]
            map_smul' := fun r v ↦ by
              ext k
              simp only [PiLp.smul_apply, Complex.real_smul, star_mul', Complex.star_def,
                Complex.conj_ofReal, RingHom.id_apply]
              ring }
        have h0_img : Lscale 0 ∈ Lscale '' convexHull ℝ
            (⋃ p ∈ Optimization.activeSupSet J g 0,
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin d)))
                (fun lam ↦ (g p lam : EReal)) 0) :=
          ⟨0, h0_sub, rfl⟩
        rw [map_zero, LinearMap.image_convexHull] at h0_img
        refine convexHull_mono ?_ h0_img
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨p, hpAct, huSub⟩ := Set.mem_iUnion₂.mp hu
        obtain ⟨hpJ, hgp0⟩ := Optimization.mem_activeSupSet_iff.mp hpAct
        rcases p with ⟨x, y⟩
        simp only [J, Set.mem_prod, mem_sphere_zero_iff_norm] at hpJ
        rcases hpJ with ⟨hx_norm, hy_norm⟩
        have hgxy : (⟪y, opVecTuple A x⟫_ℂ).re = jointOpNorm A := by
          have h0 : A + opTupleScalarMul (0 : EuclideanSpace ℂ (Fin d)) B = A := by
            ext k i j; simp
          simpa [g, h0, hsup0] using hgp0
        have hop_eq : ‖opVecTuple A x‖ = jointOpNorm A := by
          refine le_antisymm ?_ ?_
          · rw [norm_opVecTuple]; exact sqrt_sum_norm_apply_sq_le_jointOpNorm A hx_norm
          · calc
              jointOpNorm A = (⟪y, opVecTuple A x⟫_ℂ).re := hgxy.symm
              _ ≤ ‖⟪y, opVecTuple A x⟫_ℂ‖ := Complex.re_le_norm _
              _ ≤ ‖y‖ * ‖opVecTuple A x‖ := norm_inner_le_norm y (opVecTuple A x)
              _ = ‖opVecTuple A x‖ := by rw [hy_norm, one_mul]
        have hx_act : x ∈ jointOpNormActiveSet A := by
          rw [mem_jointOpNormActiveSet_iff, ← norm_opVecTuple]
          exact ⟨hx_norm, hop_eq⟩
        have hy_eq : (jointOpNorm A) • y = opVecTuple A x := by
          have hy_re : ⟪y, opVecTuple A x⟫_ℝ = (⟪y, opVecTuple A x⟫_ℂ).re := by
            rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
          have hdiff_sq : ‖(jointOpNorm A) • y - opVecTuple A x‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hA_pos.le, hy_norm, mul_one,
              real_inner_smul_left, hy_re, hgxy, hop_eq]
            ring
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
        have hu_eq : u = gradVec (x, y) := by
          rw [TauCeti.mem_subdifferential_coe_iff] at huSub
          have h1 := huSub (u - gradVec (x, y))
          have h2 : g (x, y) (u - gradVec (x, y)) =
              g (x, y) 0 + ⟪gradVec (x, y), u - gradVec (x, y)⟫_ℝ := hg_affine (x, y) _
          rw [sub_zero, innerₗ_apply_apply, h2] at h1
          have hsub_nonpos : ⟪u - gradVec (x, y), u - gradVec (x, y)⟫_ℝ ≤ 0 := by
            rw [inner_sub_right, real_inner_comm (gradVec (x, y)) (u - gradVec (x, y))]
            linarith
          rw [real_inner_self_eq_norm_sq] at hsub_nonpos
          exact sub_eq_zero.mp (norm_eq_zero.mp
            (sq_eq_zero_iff.mp (le_antisymm hsub_nonpos (sq_nonneg _))))
        refine ⟨x, hx_act, ?_⟩
        ext k
        have hyk : (jointOpNorm A) • y k = (A k).toEuclideanLin x :=
          congr_arg (fun w : Y ↦ w k) hy_eq
        have hyk' : y k = (jointOpNorm A)⁻¹ • (A k).toEuclideanLin x := by
          rw [← hyk, inv_smul_smul₀ hA_pos.ne']
        have hyk'' : y k = ((jointOpNorm A)⁻¹ : ℂ) • (A k).toEuclideanLin x := by
          rw [hyk', ← Complex.coe_smul, Complex.ofReal_inv]
        simp only [Lscale, LinearMap.coe_mk, AddHom.coe_mk, hu_eq, gradVec, WithLp.ofLp_toLp,
          hyk'']
        rw [inner_smul_right, ← Complex.ofReal_inv, ← starRingEnd_apply, map_mul,
          Complex.conj_ofReal, inner_conj_symm]
        have hAnz : (jointOpNorm A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
        refine (calc
          (jointOpNorm A : ℂ) * (↑((jointOpNorm A)⁻¹) *
              ⟪(A k).toEuclideanLin x, (B k).toEuclideanLin x⟫_ℂ) =
              ((jointOpNorm A : ℂ) * (jointOpNorm A : ℂ)⁻¹) *
              ⟪(A k).toEuclideanLin x, (B k).toEuclideanLin x⟫_ℂ := by
            rw [Complex.ofReal_inv]; ring
          _ = ⟪(A k).toEuclideanLin x, (B k).toEuclideanLin x⟫_ℂ := by
              rw [mul_inv_cancel₀ hAnz, one_mul]).symm
      obtain ⟨h, y_vec, t, hh1, hh_rank, hyS, ht_pos, ht_sum, ht_combo⟩ :=
        exists_caratheodory_pos_combo h0_mem_S
      have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
        rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)),
          Complex.finrank_real_complex, finrank_euclideanSpace_fin]
      rw [hfinrank] at hh_rank
      choose x hx_act hx_eq using hyS
      refine ⟨h, x, t, hh1, hh_rank, hx_act, ht_pos, ht_sum, fun k ↦ ?_⟩
      have hcoord := congr_arg (fun w : EuclideanSpace ℂ (Fin d) ↦ w.ofLp k) ht_combo
      rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
      refine Eq.trans ?_ hcoord
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hx_eq i]
      simp [Complex.real_smul]
  · rintro ⟨h, x, t, _, _, hx_act, ht_pos, ht_sum, horth⟩ lam
    have hsq : jointOpNorm A ^ 2 ≤ jointOpNorm (A + opTupleScalarMul lam B) ^ 2 := by
      have hsum_A : ∑ i : Fin h, t i * jointOpNorm A ^ 2 = jointOpNorm A ^ 2 := by
        rw [← Finset.sum_mul, ht_sum, one_mul]
      have horth_re : ∑ i : Fin h, t i *
          (∑ k : Fin d, (⟪(A k).toEuclideanLin (x i),
            ((opTupleScalarMul lam B) k).toEuclideanLin (x i)⟫_ℂ).re) = 0 := by
        have hcomplex : ∑ k : Fin d, lam k * (∑ i : Fin h,
            (t i : ℂ) * ⟪(A k).toEuclideanLin (x i), (B k).toEuclideanLin (x i)⟫_ℂ) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [horth k, mul_zero]
        have hre := congr_arg Complex.re hcomplex
        rw [Complex.zero_re, Complex.re_sum] at hre
        have hre' : ∑ k : Fin d, ∑ i : Fin h,
            (lam.ofLp k * ((t i : ℂ) *
              ⟪(A k).toEuclideanLin (x i), (B k).toEuclideanLin (x i)⟫_ℂ)).re = 0 := by
          simpa only [Finset.mul_sum, Complex.re_sum] using hre
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Eq.trans ?_ hre'
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hlam_k : (opTupleScalarMul lam B).ofLp k = lam.ofLp k • B.ofLp k :=
          opTupleScalarMul_apply lam B k
        rw [hlam_k, map_smul, LinearMap.smul_apply, inner_smul_right]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        ring
      calc
        jointOpNorm A ^ 2 = ∑ i : Fin h, t i * jointOpNorm A ^ 2 := hsum_A.symm
        _ = ∑ i : Fin h, t i * (∑ k : Fin d, ‖(A k).toEuclideanLin (x i)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hxi := (mem_jointOpNormActiveSet_iff A (x i)).mp (hx_act i)
          rw [← hxi.2, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
        _ = ∑ i : Fin h, t i * (∑ k : Fin d, ‖(A k).toEuclideanLin (x i)‖ ^ 2) +
            2 * ∑ i : Fin h, t i * (∑ k : Fin d, (⟪(A k).toEuclideanLin (x i),
              ((opTupleScalarMul lam B) k).toEuclideanLin (x i)⟫_ℂ).re) := by
          rw [horth_re, mul_zero, add_zero]
        _ ≤ ∑ i : Fin h, t i *
            (∑ k : Fin d, ‖((A + opTupleScalarMul lam B) k).toEuclideanLin (x i)‖ ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hti : 0 ≤ t i := (ht_pos i).le
          have hinner_i :
              t i * (∑ k : Fin d, ‖(A k).toEuclideanLin (x i)‖ ^ 2) +
                2 * (t i * ∑ k : Fin d, (⟪(A k).toEuclideanLin (x i),
                  ((opTupleScalarMul lam B) k).toEuclideanLin (x i)⟫_ℂ).re) =
              t i * ∑ k : Fin d, (‖(A k).toEuclideanLin (x i)‖ ^ 2 +
                2 * (⟪(A k).toEuclideanLin (x i),
                  ((opTupleScalarMul lam B) k).toEuclideanLin (x i)⟫_ℂ).re) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hinner_i]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hti
          have hlin : ((A + opTupleScalarMul lam B) k).toEuclideanLin (x i) =
              (A k).toEuclideanLin (x i) +
                ((opTupleScalarMul lam B) k).toEuclideanLin (x i) := by
            simp [PiLp.add_apply, map_add]
          rw [hlin, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
          linarith [sq_nonneg ‖((opTupleScalarMul lam B) k).toEuclideanLin (x i)‖]
        _ ≤ ∑ i : Fin h, t i * jointOpNorm (A + opTupleScalarMul lam B) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht_pos i).le
          have hxi := ((mem_jointOpNormActiveSet_iff A (x i)).mp (hx_act i)).1
          have hle := sqrt_sum_norm_apply_sq_le_jointOpNorm (A + opTupleScalarMul lam B) hxi
          rw [← Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        _ = jointOpNorm (A + opTupleScalarMul lam B) ^ 2 := by
          rw [← Finset.sum_mul, ht_sum, one_mul]
    exact (sq_le_sq₀ (jointOpNorm_nonneg A)
      (jointOpNorm_nonneg (A + opTupleScalarMul lam B))).mp hsq

/-! ### Unnumbered Section 2 Result: Hilbert-Space Subspace Orthogonality with Carathéodory Bound -/

private lemma inner_apply_orthog_eq_zero_of_normAttaining
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (A : ℋ →L[ℂ] 𝒦) (ℋ₁ : Submodule ℂ ℋ)
    (hAtt : {x : ℋ | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1})
    {u v : ℋ} (hu : u ∈ ℋ₁) (hv : v ∈ ℋ₁ᗮ) :
    ⟪A u, A v⟫_ℂ = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    let z : ℋ := (‖u‖⁻¹ : ℂ) • u
    have hz_mem : z ∈ ℋ₁ := ℋ₁.smul_mem _ hu
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hun]
    have hz_att : ‖A z‖ = ‖A‖ := by
      have hzS : z ∈ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1} := ⟨hz_mem, hz_norm⟩
      rw [← hAtt] at hzS
      exact hzS.2
    suffices hzv : ⟪A z, A v⟫_ℂ = 0 by
      have hu_eq : u = (‖u‖ : ℂ) • z := by
        simp [z, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hun)]
      rw [hu_eq, map_smul, inner_smul_left, hzv, mul_zero]
    by_contra hne
    let α : ℂ := star ⟪A z, A v⟫_ℂ
    have hα_pos : 0 < ‖⟪A z, A v⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hquad : ∀ t : ℝ,
        2 * t * ‖⟪A z, A v⟫_ℂ‖ ^ 2 ≤
          t ^ 2 * ‖α‖ ^ 2 * (‖A‖ ^ 2 * ‖v‖ ^ 2 - ‖A v‖ ^ 2) := by
      intro t
      let w : ℋ := z + (t • α) • v
      have hw_orth : ⟪z, (t • α) • v⟫_ℂ = 0 := by
        rw [inner_smul_right, ℋ₁.inner_right_of_mem_orthogonal hz_mem hv, mul_zero]
      have hw_norm_sq : ‖w‖ ^ 2 = 1 + t ^ 2 * ‖α‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ) z ((t • α) • v), hz_norm, one_pow, RCLike.re_to_complex,
          hw_orth, Complex.zero_re, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
          sq_abs]
        ring
      have hAw_le : ‖A w‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w‖ ^ 2 := by
        exact (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm w) 2).trans (by ring_nf; exact le_rfl)
      have hAw_exp : ‖A w‖ ^ 2 =
          ‖A‖ ^ 2 + 2 * t * ‖⟪A z, A v⟫_ℂ‖ ^ 2 + t ^ 2 * ‖α‖ ^ 2 * ‖A v‖ ^ 2 := by
        have hlin : A w = A z + (t • α) • A v := by simp [w, map_add, map_smul]
        rw [hlin, norm_add_sq (𝕜 := ℂ) (A z) ((t • α) • A v), hz_att, RCLike.re_to_complex,
          inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        have hinner_val : ((t • α) * ⟪A z, A v⟫_ℂ).re = t * ‖⟪A z, A v⟫_ℂ‖ ^ 2 := by
          rw [Complex.real_smul, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          dsimp only [α]
          rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hinner_val]
        ring
      rw [hAw_exp, hw_norm_sq] at hAw_le
      nlinarith
    let C : ℝ := |‖α‖ ^ 2 * (‖A‖ ^ 2 * ‖v‖ ^ 2 - ‖A v‖ ^ 2)| + 1
    have hC_pos : 0 < C := by positivity
    let t₀ : ℝ := ‖⟪A z, A v⟫_ℂ‖ ^ 2 / C
    have ht₀_pos : 0 < t₀ := div_pos hα_pos hC_pos
    have hq := hquad t₀
    have hbound : t₀ ^ 2 * ‖α‖ ^ 2 * (‖A‖ ^ 2 * ‖v‖ ^ 2 - ‖A v‖ ^ 2) ≤ t₀ ^ 2 * C := by
      have hleC : ‖α‖ ^ 2 * (‖A‖ ^ 2 * ‖v‖ ^ 2 - ‖A v‖ ^ 2) ≤ C :=
        (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      calc
        t₀ ^ 2 * ‖α‖ ^ 2 * (‖A‖ ^ 2 * ‖v‖ ^ 2 - ‖A v‖ ^ 2) =
            t₀ ^ 2 * (‖α‖ ^ 2 * (‖A‖ ^ 2 * ‖v‖ ^ 2 - ‖A v‖ ^ 2)) := by ring
        _ ≤ t₀ ^ 2 * C := mul_le_mul_of_nonneg_left hleC (sq_nonneg t₀)
    have hmul : t₀ ^ 2 * C = t₀ * ‖⟪A z, A v⟫_ℂ‖ ^ 2 := by
      dsimp only [t₀]; field_simp [hC_pos.ne']
    nlinarith

private lemma exists_orthog_witness_global_min
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    {r : ℕ} (A : ℋ →L[ℂ] 𝒦) (ℋ₁ : Submodule ℂ ℋ) [FiniteDimensional ℂ ℋ₁]
    (L : EuclideanSpace ℂ (Fin r) →L[ℝ] (ℋ →L[ℂ] 𝒦))
    (hAtt : {x : ℋ | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1})
    (hOrtho : ‖A.comp ℋ₁ᗮ.subtypeL‖ < ‖A‖)
    (hmin : ∀ lam : EuclideanSpace ℂ (Fin r), ‖A‖ ≤ ‖A + L lam‖)
    (hS₁_ne : (Metric.sphere (0 : ↥ℋ₁) 1).Nonempty)
    (hS₁_comp : IsCompact (Metric.sphere (0 : ↥ℋ₁) 1))
    (hF_conv : ConvexOn ℝ Set.univ
      (Optimization.supEnvelope (Metric.sphere (0 : ↥ℋ₁) 1)
        (fun (z : ↥ℋ₁) (lam : EuclideanSpace ℂ (Fin r)) ↦ ‖(A + L lam) (z : ℋ)‖)))
    (hF_zero : Optimization.supEnvelope (Metric.sphere (0 : ↥ℋ₁) 1)
      (fun (z : ↥ℋ₁) (lam : EuclideanSpace ℂ (Fin r)) ↦ ‖(A + L lam) (z : ℋ)‖) 0 = ‖A‖)
    (lam : EuclideanSpace ℂ (Fin r)) :
    ‖A‖ ≤ Optimization.supEnvelope (Metric.sphere (0 : ↥ℋ₁) 1)
      (fun (z : ↥ℋ₁) (lam : EuclideanSpace ℂ (Fin r)) ↦ ‖(A + L lam) (z : ℋ)‖) lam := by
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_lt (norm_nonneg _) hOrtho
  let S₁ : Set ↥ℋ₁ := Metric.sphere (0 : ↥ℋ₁) 1
  let Φ : EuclideanSpace ℂ (Fin r) → (ℋ →L[ℂ] 𝒦) := fun mu ↦ A + L mu
  let f : ↥ℋ₁ → EuclideanSpace ℂ (Fin r) → ℝ := fun z mu ↦ ‖Φ mu (z : ℋ)‖
  let F : EuclideanSpace ℂ (Fin r) → ℝ := Optimization.supEnvelope S₁ f
  change ‖A‖ ≤ F lam
  by_contra hlt
  push Not at hlt
  set Δ : ℝ := ‖A‖ - F lam
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  let m : ℝ := ‖A.comp ℋ₁ᗮ.subtypeL‖
  have hm_nonneg : 0 ≤ m := norm_nonneg _
  have hm_lt : m < ‖A‖ := hOrtho
  set c₀ : ℝ := ‖A‖ ^ 2 - ((m + ‖A‖) / 2) ^ 2
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have h1 : (m + ‖A‖) / 2 < ‖A‖ := by linarith
    have h2 : 0 ≤ (m + ‖A‖) / 2 := by linarith
    nlinarith
  set K : ℝ := 2 * ‖L lam‖ * (‖A‖ + 1) + 1
  have hK_pos : 0 < K := by positivity
  set t : ℝ := min 1 (min (‖A‖ / Δ) (min (((‖A‖ - m) / 2) / (‖L lam‖ + 1))
    (min (1 / (‖L lam‖ + 1)) ((‖A‖ * Δ * c₀) / (2 * K ^ 2)))))
  have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (div_pos hA_pos hΔ_pos)
    (lt_min (div_pos (by linarith) (by positivity))
      (lt_min (div_pos zero_lt_one (by positivity)) (div_pos (by positivity) (by positivity)))))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_Δ : t * Δ ≤ ‖A‖ :=
    (le_div_iff₀ hΔ_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ht_m : t * ‖L lam‖ ≤ (‖A‖ - m) / 2 := by
    have h1 : t * (‖L lam‖ + 1) ≤ (‖A‖ - m) / 2 := (le_div_iff₀ (by positivity)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith
  have ht_L1 : t * ‖L lam‖ ≤ 1 := by
    have h1 : t * (‖L lam‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    nlinarith
  have ht_quad : t * K ^ 2 ≤ ‖A‖ * Δ * c₀ / 2 := by
    have h1 : t * (2 * K ^ 2) ≤ ‖A‖ * Δ * c₀ := (le_div_iff₀ (by positivity)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    linarith
  let lam' : EuclideanSpace ℂ (Fin r) := t • lam
  have hF_lam' : F lam' ≤ ‖A‖ - t * Δ := by
    have hconv_step := hF_conv.2 (Set.mem_univ (0 : EuclideanSpace ℂ (Fin r)))
      (Set.mem_univ lam) (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    rw [smul_zero, zero_add] at hconv_step
    change F lam' ≤ (1 - t) * F 0 + t * F lam at hconv_step
    have hF0' : F 0 = ‖A‖ := hF_zero
    rw [hF0'] at hconv_step
    dsimp only [Δ]
    linarith
  have hF_lam'_nonneg : 0 ≤ F lam' := by
    obtain ⟨z₀, hz₀⟩ := hS₁_ne
    exact (norm_nonneg _).trans (Optimization.le_supEnvelope (Φ := f) hS₁_comp
      (((Φ lam').continuous.comp continuous_subtype_val).norm.continuousOn) hz₀)
  have hL_lam' : ‖L lam'‖ = t * ‖L lam‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have ha_gap_raw : t * Δ * ‖A‖ ≤ ‖A‖ ^ 2 - F lam' ^ 2 := by
    have h1 : F lam' ^ 2 ≤ (‖A‖ - t * Δ) ^ 2 := pow_le_pow_left₀ hF_lam'_nonneg hF_lam' 2
    have h2 : (t * Δ) ^ 2 ≤ t * Δ * ‖A‖ := by nlinarith [mul_pos ht_pos hΔ_pos]
    nlinarith
  have hd_gap_raw : c₀ ≤ ‖A‖ ^ 2 - (m + ‖L lam'‖) ^ 2 := by
    dsimp only [c₀]; have hmd : m + ‖L lam'‖ ≤ (m + ‖A‖) / 2 := by linarith
    nlinarith [norm_nonneg (L lam')]
  have hb_le_raw : 2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2 ≤ t * K := by
    dsimp only [K]; nlinarith [norm_nonneg (L lam')]
  have hb_nonneg_raw : 0 ≤ 2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2 := by positivity
  have ha_nonneg_raw : 0 ≤ F lam' ^ 2 := sq_nonneg _
  have hd_nonneg_raw : 0 ≤ (m + ‖L lam'‖) ^ 2 := sq_nonneg _
  have ha_pos_gap_raw : 0 < ‖A‖ ^ 2 - F lam' ^ 2 :=
    lt_of_lt_of_le (by positivity) ha_gap_raw
  have hd_pos_gap_raw : 0 < ‖A‖ ^ 2 - (m + ‖L lam'‖) ^ 2 :=
    lt_of_lt_of_le hc₀_pos hd_gap_raw
  have hb_sq_lt_raw :
      (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) ^ 2 <
        (‖A‖ ^ 2 - F lam' ^ 2) * (‖A‖ ^ 2 - (m + ‖L lam'‖) ^ 2) := by
    have h1 : (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) ^ 2 ≤ (t * K) ^ 2 :=
      pow_le_pow_left₀ hb_nonneg_raw hb_le_raw 2
    have h2 : (t * K) ^ 2 = t * (t * K ^ 2) := by ring
    have h3 : t * (t * K ^ 2) ≤ t * (‖A‖ * Δ * c₀ / 2) :=
      mul_le_mul_of_nonneg_left ht_quad ht_pos.le
    have h4 : t * (‖A‖ * Δ * c₀ / 2) < (t * Δ * ‖A‖) * c₀ := by
      have hpos : 0 < t * Δ * ‖A‖ * c₀ := mul_pos (mul_pos (mul_pos ht_pos hΔ_pos) hA_pos) hc₀_pos
      linarith [show t * (‖A‖ * Δ * c₀ / 2) = (t * Δ * ‖A‖ * c₀) / 2 by ring]
    have h5 : (t * Δ * ‖A‖) * c₀ ≤
        (‖A‖ ^ 2 - F lam' ^ 2) * (‖A‖ ^ 2 - (m + ‖L lam'‖) ^ 2) :=
      mul_le_mul ha_gap_raw hd_gap_raw hc₀_pos.le ha_pos_gap_raw.le
    linarith
  have hΦ_ptwise : ∀ x : ℋ,
      ‖Φ lam' x‖ ^ 2 ≤
        F lam' ^ 2 * ‖ℋ₁.starProjection x‖ ^ 2 +
          2 * (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) *
            ‖ℋ₁.starProjection x‖ * ‖ℋ₁ᗮ.starProjection x‖ +
          (m + ‖L lam'‖) ^ 2 * ‖ℋ₁ᗮ.starProjection x‖ ^ 2 := by
    intro x
    let u : ℋ := ℋ₁.starProjection x
    let v : ℋ := ℋ₁ᗮ.starProjection x
    have hu_mem : u ∈ ℋ₁ := Submodule.starProjection_apply_mem _ _
    have hv_mem : v ∈ ℋ₁ᗮ := Submodule.starProjection_apply_mem _ _
    have huv_sum : u + v = x := Submodule.starProjection_add_starProjection_orthogonal x
    have hΦu_le : ‖Φ lam' u‖ ≤ F lam' * ‖u‖ := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
        let z : ↥ℋ₁ := (‖u‖⁻¹ : ℂ) • ⟨u, hu_mem⟩
        have hzS : z ∈ S₁ := by
          simp only [S₁, mem_sphere_zero_iff_norm, z, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_norm]
          exact inv_mul_cancel₀ hun
        have hfz_le : ‖Φ lam' (z : ℋ)‖ ≤ F lam' :=
          Optimization.le_supEnvelope (Φ := f) hS₁_comp
            (((Φ lam').continuous.comp continuous_subtype_val).norm.continuousOn) hzS
        have hu_eq : u = (‖u‖ : ℂ) • (z : ℋ) := by
          simp [z, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hun)]
        calc
          ‖Φ lam' u‖ = ‖(‖u‖ : ℂ) • Φ lam' (z : ℋ)‖ := by conv_lhs => rw [hu_eq, map_smul]
          _ = ‖u‖ * ‖Φ lam' (z : ℋ)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
          _ ≤ ‖u‖ * F lam' := mul_le_mul_of_nonneg_left hfz_le (norm_nonneg u)
          _ = F lam' * ‖u‖ := mul_comm _ _
    have hΦv_le : ‖Φ lam' v‖ ≤ (m + ‖L lam'‖) * ‖v‖ := by
      have hAv : ‖A v‖ ≤ m * ‖v‖ := (A.comp ℋ₁ᗮ.subtypeL).le_opNorm ⟨v, hv_mem⟩
      have hLv : ‖L lam' v‖ ≤ ‖L lam'‖ * ‖v‖ := (L lam').le_opNorm v
      calc
        ‖Φ lam' v‖ = ‖A v + L lam' v‖ := rfl
        _ ≤ ‖A v‖ + ‖L lam' v‖ := norm_add_le _ _
        _ ≤ m * ‖v‖ + ‖L lam'‖ * ‖v‖ := add_le_add hAv hLv
        _ = (m + ‖L lam'‖) * ‖v‖ := by ring
    have h2cross :
        2 * (⟪Φ lam' u, Φ lam' v⟫_ℂ).re ≤
          2 * (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) * ‖u‖ * ‖v‖ := by
      have hAuAv : ⟪A u, A v⟫_ℂ = 0 :=
        inner_apply_orthog_eq_zero_of_normAttaining A ℋ₁ hAtt hu_mem hv_mem
      have hsplit : ⟪Φ lam' u, Φ lam' v⟫_ℂ =
          ⟪A u, L lam' v⟫_ℂ + ⟪L lam' u, A v⟫_ℂ + ⟪L lam' u, L lam' v⟫_ℂ := by
        simp only [Φ, add_apply, inner_add_left, inner_add_right, hAuAv]; ring
      have h1 : (⟪Φ lam' u, Φ lam' v⟫_ℂ).re ≤
          (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) * ‖u‖ * ‖v‖ := by
        calc
          (⟪Φ lam' u, Φ lam' v⟫_ℂ).re ≤ ‖⟪Φ lam' u, Φ lam' v⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖⟪A u, L lam' v⟫_ℂ + ⟪L lam' u, A v⟫_ℂ‖ + ‖⟪L lam' u, L lam' v⟫_ℂ‖ := by
            rw [hsplit]; exact norm_add_le _ _
          _ ≤ (‖⟪A u, L lam' v⟫_ℂ‖ + ‖⟪L lam' u, A v⟫_ℂ‖) + ‖⟪L lam' u, L lam' v⟫_ℂ‖ := by
            gcongr; exact norm_add_le _ _
          _ ≤ ‖A u‖ * ‖L lam' v‖ + ‖L lam' u‖ * ‖A v‖ + ‖L lam' u‖ * ‖L lam' v‖ := by
            gcongr <;> exact norm_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖u‖) * (‖L lam'‖ * ‖v‖) + (‖L lam'‖ * ‖u‖) * (‖A‖ * ‖v‖) +
              (‖L lam'‖ * ‖u‖) * (‖L lam'‖ * ‖v‖) := by
            gcongr
            · exact A.le_opNorm u
            · exact (L lam').le_opNorm v
            · exact (L lam').le_opNorm u
            · exact A.le_opNorm v
            · exact (L lam').le_opNorm u
            · exact (L lam').le_opNorm v
          _ = (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) * ‖u‖ * ‖v‖ := by ring
      linarith [h1]
    have ha_sq : ‖Φ lam' u‖ ^ 2 ≤ F lam' ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hΦu_le 2
    have hd_sq : ‖Φ lam' v‖ ^ 2 ≤ (m + ‖L lam'‖) ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hΦv_le 2
    calc
      ‖Φ lam' x‖ ^ 2 = ‖Φ lam' u + Φ lam' v‖ ^ 2 := by rw [← huv_sum, map_add]
      _ = ‖Φ lam' u‖ ^ 2 + 2 * (⟪Φ lam' u, Φ lam' v⟫_ℂ).re + ‖Φ lam' v‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ) (Φ lam' u) (Φ lam' v), RCLike.re_to_complex]
      _ ≤ F lam' ^ 2 * ‖u‖ ^ 2 +
            2 * (2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2) * ‖u‖ * ‖v‖ +
            (m + ‖L lam'‖) ^ 2 * ‖v‖ ^ 2 := by linarith
  generalize hb_eq : 2 * ‖A‖ * ‖L lam'‖ + ‖L lam'‖ ^ 2 = b_cross
    at hb_nonneg_raw hb_sq_lt_raw hΦ_ptwise
  generalize ha_eq : F lam' ^ 2 = a at ha_nonneg_raw ha_pos_gap_raw hb_sq_lt_raw hΦ_ptwise
  generalize hd_eq : (m + ‖L lam'‖) ^ 2 = d at hd_nonneg_raw hd_pos_gap_raw hb_sq_lt_raw hΦ_ptwise
  generalize hN_eq : ‖A‖ = N at hA_pos ha_pos_gap_raw hd_pos_gap_raw hb_sq_lt_raw hΦ_ptwise ⊢
  clear ha_eq hd_eq hb_eq
  set ε₀ : ℝ :=
    min ((N ^ 2 - a) / 2)
      (min ((N ^ 2 - d) / 2)
        (((N ^ 2 - a) * (N ^ 2 - d) - b_cross ^ 2) / (2 * ((N ^ 2 - a) + (N ^ 2 - d)))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (by linarith) (lt_min (by linarith) (div_pos (by linarith) (by positivity)))
  have hε₀_le1 : ε₀ ≤ (N ^ 2 - a) / 2 := min_le_left _ _
  have hε₀_le2 : ε₀ ≤ (N ^ 2 - d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_le3 :
      ε₀ ≤ ((N ^ 2 - a) * (N ^ 2 - d) - b_cross ^ 2) / (2 * ((N ^ 2 - a) + (N ^ 2 - d))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hN_minus_ε : 0 ≤ N ^ 2 - ε₀ := by linarith
  have hε_a_pos : 0 < N ^ 2 - ε₀ - a := by linarith
  have hdisc_pos : 0 ≤ (N ^ 2 - ε₀ - a) * (N ^ 2 - ε₀ - d) - b_cross ^ 2 := by
    have hmul_bound :
        ε₀ * ((N ^ 2 - a) + (N ^ 2 - d)) ≤ ((N ^ 2 - a) * (N ^ 2 - d) - b_cross ^ 2) / 2 := by
      have h1 : ε₀ * (2 * ((N ^ 2 - a) + (N ^ 2 - d))) ≤
          (N ^ 2 - a) * (N ^ 2 - d) - b_cross ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hε₀_le3
      linarith
    have hid : (N ^ 2 - ε₀ - a) * (N ^ 2 - ε₀ - d) - b_cross ^ 2 =
        ((N ^ 2 - a) * (N ^ 2 - d) - b_cross ^ 2) -
          ε₀ * ((N ^ 2 - a) + (N ^ 2 - d)) + ε₀ ^ 2 := by ring
    rw [hid]
    linarith [sq_nonneg ε₀]
  have hΦ_bound : ∀ x : ℋ, ‖Φ lam' x‖ ≤ Real.sqrt (N ^ 2 - ε₀) * ‖x‖ := by
    intro x
    suffices hsq_x : ‖Φ lam' x‖ ^ 2 ≤ (N ^ 2 - ε₀) * ‖x‖ ^ 2 by
      have hrhs : (N ^ 2 - ε₀) * ‖x‖ ^ 2 = (Real.sqrt (N ^ 2 - ε₀) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hN_minus_ε]
      rw [hrhs] at hsq_x
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq_x
    have huv_sum : ℋ₁.starProjection x + ℋ₁ᗮ.starProjection x = x :=
      Submodule.starProjection_add_starProjection_orthogonal x
    have huv_orth : ⟪ℋ₁.starProjection x, ℋ₁ᗮ.starProjection x⟫_ℂ = 0 :=
      ℋ₁.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.starProjection_apply_mem _ _)
    have hx_pyth : ‖x‖ ^ 2 = ‖ℋ₁.starProjection x‖ ^ 2 + ‖ℋ₁ᗮ.starProjection x‖ ^ 2 := by
      conv_lhs => rw [← huv_sum]
      rw [norm_add_sq (𝕜 := ℂ) (ℋ₁.starProjection x) (ℋ₁ᗮ.starProjection x),
        RCLike.re_to_complex, huv_orth, Complex.zero_re]
      ring
    have hpt := hΦ_ptwise x
    generalize hu_eq : ‖ℋ₁.starProjection x‖ = su at hx_pyth hpt
    generalize hv_eq : ‖ℋ₁ᗮ.starProjection x‖ = sv at hx_pyth hpt
    clear hu_eq hv_eq
    have hquad_nonneg :
        0 ≤ (N ^ 2 - ε₀ - a) * su ^ 2 - 2 * b_cross * su * sv +
          (N ^ 2 - ε₀ - d) * sv ^ 2 := by
      have hmul_nonneg :
          0 ≤ (N ^ 2 - ε₀ - a) *
            ((N ^ 2 - ε₀ - a) * su ^ 2 - 2 * b_cross * su * sv +
              (N ^ 2 - ε₀ - d) * sv ^ 2) := by
        have hid :
            (N ^ 2 - ε₀ - a) *
                ((N ^ 2 - ε₀ - a) * su ^ 2 - 2 * b_cross * su * sv +
                  (N ^ 2 - ε₀ - d) * sv ^ 2) =
              ((N ^ 2 - ε₀ - a) * su - b_cross * sv) ^ 2 +
                ((N ^ 2 - ε₀ - a) * (N ^ 2 - ε₀ - d) - b_cross ^ 2) * sv ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc_pos (sq_nonneg sv))
      exact nonneg_of_mul_nonneg_right hmul_nonneg hε_a_pos
    rw [hx_pyth]
    linarith
  have hΦ_norm_le : ‖Φ lam'‖ ≤ Real.sqrt (N ^ 2 - ε₀) :=
    ContinuousLinearMap.opNorm_le_bound (Φ lam') (Real.sqrt_nonneg _) hΦ_bound
  have hΦ_norm_lt : ‖Φ lam'‖ < N :=
    hΦ_norm_le.trans_lt ((Real.sqrt_lt' hA_pos).mpr (by linarith))
  have hΦ_norm_ge : N ≤ ‖Φ lam'‖ := by
    rw [← hN_eq]
    exact hmin lam'
  linarith

private lemma exists_orthog_witness_subdiff_eq
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    {r : ℕ} (A : ℋ →L[ℂ] 𝒦) (ℋ₁ : Submodule ℂ ℋ) (hA_pos : 0 < ‖A‖)
    (hAtt : {x : ℋ | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1})
    (B_op : Fin r → (ℋ →L[ℂ] 𝒦)) (z : ↥ℋ₁) (hz_norm : ‖(z : ℋ)‖ = 1)
    (u : EuclideanSpace ℂ (Fin r))
    (huSub : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin r)))
      (fun lam : EuclideanSpace ℂ (Fin r) ↦
        (‖(A + ∑ j : Fin r, lam.ofLp j • B_op j) (z : ℋ)‖ : EReal)) 0) :
    u = WithLp.toLp 2 (fun j : Fin r ↦ (‖A‖⁻¹ : ℂ) * star ⟪A (z : ℋ), B_op j (z : ℋ)⟫_ℂ) := by
  let g_z : EuclideanSpace ℂ (Fin r) :=
    WithLp.toLp 2 (fun j : Fin r ↦ (‖A‖⁻¹ : ℂ) * star ⟪A (z : ℋ), B_op j (z : ℋ)⟫_ℂ)
  change u = g_z
  have hAz_norm : ‖A (z : ℋ)‖ = ‖A‖ := by
    have hzS : (z : ℋ) ∈ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1} := ⟨z.2, hz_norm⟩
    rw [← hAtt] at hzS
    exact hzS.2
  have hg_inner (lam : EuclideanSpace ℂ (Fin r)) :
      ⟪g_z, lam⟫_ℝ = ‖A‖⁻¹ * (⟪A (z : ℋ), (∑ j : Fin r, lam.ofLp j • B_op j) (z : ℋ)⟫_ℂ).re := by
    rw [PiLp.inner_apply, sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g_z, smul_apply, inner_smul_right, real_inner_eq_re_inner ℂ, RCLike.re_to_complex,
      RCLike.inner_apply', starRingEnd_apply, map_mul, star_star]
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm ⟪A (z : ℋ), B_op j (z : ℋ)⟫_ℂ]
  rw [TauCeti.mem_subdifferential_coe_iff] at huSub
  have hdir (w : EuclideanSpace ℂ (Fin r)) : ⟪w, u⟫_ℝ ≤ ⟪g_z, w⟫_ℝ := by
    by_contra hlt
    push Not at hlt
    let Lw : 𝒦 := (∑ j : Fin r, w.ofLp j • B_op j) (z : ℋ)
    let δ_dir : ℝ := ⟪w, u⟫_ℝ - ⟪g_z, w⟫_ℝ
    have hδ_dir_pos : 0 < δ_dir := sub_pos.mpr hlt
    let M : ℝ := ‖Lw‖ ^ 2 + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
    let s : ℝ := min 1 (min (‖A‖ / (|⟪w, u⟫_ℝ| + 1)) ((2 * ‖A‖ * δ_dir) / (2 * M)))
    have hs_pos : 0 < s := by positivity
    have hsub_s := huSub (s • w)
    have h0_val : ‖(A + ∑ j : Fin r, (0 : EuclideanSpace ℂ (Fin r)).ofLp j • B_op j) (z : ℋ)‖ =
        ‖A‖ := by simp [hAz_norm]
    rw [sub_zero, h0_val, innerₗ_apply_apply, real_inner_smul_left] at hsub_s
    have hsw_op : (A + ∑ j : Fin r, (s • w).ofLp j • B_op j) (z : ℋ) = A (z : ℋ) + s • Lw := by
      simp only [add_apply, sum_apply, smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
        Complex.real_smul, mul_smul, ← Finset.smul_sum, Lw]
      rw [← Complex.coe_smul]
    rw [hsw_op] at hsub_s
    have hnonneg_lhs : 0 ≤ ‖A‖ + s * ⟪w, u⟫_ℝ := by
      have h1 : s * (|⟪w, u⟫_ℝ| + 1) ≤ ‖A‖ :=
        (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : -|⟪w, u⟫_ℝ| ≤ ⟪w, u⟫_ℝ := neg_abs_le ⟪w, u⟫_ℝ
      nlinarith [abs_nonneg ⟪w, u⟫_ℝ]
    have hsq_s : (‖A‖ + s * ⟪w, u⟫_ℝ) ^ 2 ≤ ‖A (z : ℋ) + s • Lw‖ ^ 2 :=
      pow_le_pow_left₀ hnonneg_lhs hsub_s 2
    have hfz_sq : ‖A (z : ℋ) + s • Lw‖ ^ 2 =
        ‖A‖ ^ 2 + 2 * s * (⟪A (z : ℋ), Lw⟫_ℂ).re + s ^ 2 * ‖Lw‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ) (A (z : ℋ)) (s • Lw), hAz_norm, RCLike.re_to_complex,
        norm_smul, Real.norm_of_nonneg hs_pos.le, ← Complex.coe_smul, inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hinner_id : (⟪A (z : ℋ), Lw⟫_ℂ).re = ‖A‖ * ⟪g_z, w⟫_ℝ := by
      rw [hg_inner w]; field_simp [hA_pos.ne']; rfl
    have hs_bound : s * M ≤ ‖A‖ * δ_dir := by
      have h1 : s * (2 * M) ≤ 2 * ‖A‖ * δ_dir :=
        (le_div_iff₀ (mul_pos zero_lt_two hM_pos)).mp
          ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have hLw_le : s ^ 2 * ‖Lw‖ ^ 2 ≤ s * (s * M) := by
      have : ‖Lw‖ ^ 2 ≤ M := le_add_of_nonneg_right zero_le_one
      nlinarith [sq_nonneg s]
    have hs_quad_bound : s ^ 2 * ‖Lw‖ ^ 2 ≤ s * (‖A‖ * δ_dir) :=
      hLw_le.trans (mul_le_mul_of_nonneg_left hs_bound hs_pos.le)
    have h0_sq : 0 ≤ s ^ 2 * ⟪w, u⟫_ℝ ^ 2 := by positivity
    have h0_step : 0 < s * (‖A‖ * δ_dir) := mul_pos hs_pos (mul_pos hA_pos hδ_dir_pos)
    have hlin_id :
        (‖A‖ + s * ⟪w, u⟫_ℝ) ^ 2 =
          ‖A‖ ^ 2 + 2 * s * (‖A‖ * ⟪g_z, w⟫_ℝ) + 2 * (s * (‖A‖ * δ_dir)) +
            s ^ 2 * ⟪w, u⟫_ℝ ^ 2 := by dsimp only [δ_dir]; ring
    rw [hfz_sq, hinner_id] at hsq_s
    rw [hlin_id] at hsq_s
    linarith
  have h1 := hdir (u - g_z)
  have hsub_nonpos : ⟪u - g_z, u - g_z⟫_ℝ ≤ 0 := by
    rw [inner_sub_right, real_inner_comm g_z (u - g_z)]; linarith
  rw [real_inner_self_eq_norm_sq] at hsub_nonpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_nonpos (sq_nonneg _))))

/-- **Unnumbered Section 2 Hilbert-space subspace orthogonality result** (Section 2, lines 261 &
265 of `Subdifferential_of_the_joint_numerical_radius.tex`) of
Grover–Singla (`arXiv:2201.03055v2`):
let `ℋ, 𝒦` be complex Hilbert spaces, `A : ℋ →L[ℂ] 𝒦`, and `ℋ₁ ≤ ℋ` a finite-dimensional
subspace such that `{x ∈ ℋ : ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x ∈ ℋ : x ∈ ℋ₁ ∧ ‖x‖ = 1}` and
`‖A|_{ℋ₁ᗮ}‖ < ‖A‖`. Then for any finite-dimensional subspace `𝒲 ≤ ℋ →L[ℂ] 𝒦`,
`‖A + B‖ ≥ ‖A‖` for all `B ∈ 𝒲` if and only if there exist `1 ≤ h ≤ 2 dim(𝒲) + 1` (and
`h ≤ dim(ℋ₁)`) orthonormal norm-attaining vectors `x₁, …, x_h ∈ ℋ₁` and positive scalars
`t₁, …, t_h > 0` with `∑ i, t_i = 1` such that `∑ i, t_i ⟪A x_i, B x_i⟫ = 0` for all `B ∈ 𝒲`. -/
theorem exists_orthog_witness_of_finiteDim_normAttaining
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (A : ℋ →L[ℂ] 𝒦) (ℋ₁ : Submodule ℂ ℋ) [FiniteDimensional ℂ ℋ₁]
    (hAtt : {x : ℋ | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} = {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1})
    (hOrtho : ‖A.comp ℋ₁ᗮ.subtypeL‖ < ‖A‖)
    (𝒲 : Submodule ℂ (ℋ →L[ℂ] 𝒦)) [FiniteDimensional ℂ 𝒲] :
    (∀ B ∈ 𝒲, ‖A‖ ≤ ‖A + B‖) ↔
      ∃ (h : ℕ) (x : Fin h → ℋ) (t : Fin h → ℝ),
        1 ≤ h ∧ h ≤ 2 * Module.finrank ℂ 𝒲 + 1 ∧ h ≤ Module.finrank ℂ ℋ₁ ∧
        Orthonormal ℂ x ∧
        (∀ i : Fin h, x i ∈ ℋ₁ ∧ ‖x i‖ = 1 ∧ ‖A (x i)‖ = ‖A‖) ∧
        (∀ i : Fin h, 0 < t i) ∧
        (∑ i : Fin h, t i) = 1 ∧
        ∀ B ∈ 𝒲, ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B (x i)⟫_ℂ = 0 := by
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_lt (norm_nonneg _) hOrtho
  constructor
  · intro hmin
    let r : ℕ := Module.finrank ℂ 𝒲
    let b : Module.Basis (Fin r) ℂ 𝒲 := Module.finBasis ℂ 𝒲
    let L : EuclideanSpace ℂ (Fin r) →L[ℝ] (ℋ →L[ℂ] 𝒦) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun lam ↦ ∑ j : Fin r, lam.ofLp j • (b j : ℋ →L[ℂ] 𝒦)
          map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [PiLp.smul_apply, Complex.real_smul, Complex.coe_smul, mul_smul,
              Finset.smul_sum, RingHom.id_apply] }
    have hL_mem (lam : EuclideanSpace ℂ (Fin r)) : L lam ∈ 𝒲 := by
      change ∑ j : Fin r, lam.ofLp j • (b j : ℋ →L[ℂ] 𝒦) ∈ 𝒲
      exact Submodule.sum_mem 𝒲 fun j _ ↦ 𝒲.smul_mem (lam.ofLp j) (b j).2
    let S₁ : Set ↥ℋ₁ := Metric.sphere (0 : ↥ℋ₁) 1
    have hS₁_ne : S₁.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hH1_bot : ℋ₁ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hz
        by_contra hzne
        have hzn : ‖(⟨z, hz⟩ : ↥ℋ₁)‖ ≠ 0 := norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mp hzne)
        have hmem : (‖(⟨z, hz⟩ : ↥ℋ₁)‖⁻¹ : ℂ) • (⟨z, hz⟩ : ↥ℋ₁) ∈ S₁ := by
          simp only [S₁, mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hzn]
        rw [hemp] at hmem; exact Set.notMem_empty _ hmem
      have hH1_orth : ℋ₁ᗮ = ⊤ := by rw [hH1_bot, Submodule.bot_orthogonal_eq_top]
      have hA_le : ‖A‖ ≤ ‖A.comp ℋ₁ᗮ.subtypeL‖ :=
        ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦
          (A.comp ℋ₁ᗮ.subtypeL).le_opNorm ⟨x, by rw [hH1_orth]; trivial⟩
      linarith
    have hS₁_comp : IsCompact S₁ := isCompact_sphere 0 1
    let f : ↥ℋ₁ → EuclideanSpace ℂ (Fin r) → ℝ := fun z lam ↦ ‖(A + L lam) (z : ℋ)‖
    let F : EuclideanSpace ℂ (Fin r) → ℝ := Optimization.supEnvelope S₁ f
    have hF_zero : F 0 = ‖A‖ := by
      have hfz0 : ∀ z ∈ S₁, f z 0 = ‖A‖ := by
        intro z hz
        simp only [S₁, mem_sphere_zero_iff_norm] at hz
        have hzS : (z : ℋ) ∈ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1} := ⟨z.2, hz⟩
        rw [← hAtt] at hzS; simp [f, map_zero L, hzS.2]
      refine le_antisymm ?_ ?_
      · rw [Optimization.supEnvelope_le_iff (Φ := f) hS₁_ne hS₁_comp
          (((A + L 0).continuous.comp continuous_subtype_val).norm.continuousOn)]
        exact fun z hz ↦ (hfz0 z hz).le
      · obtain ⟨z₀, hz₀⟩ := hS₁_ne
        rw [← hfz0 z₀ hz₀]
        exact Optimization.le_supEnvelope (Φ := f) hS₁_comp
          (((A + L 0).continuous.comp continuous_subtype_val).norm.continuousOn) hz₀
    have hconv_f : ∀ z ∈ S₁, ConvexOn ℝ Set.univ (f z) := fun z _ ↦
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        have hcomb : A + L (a • u + b • v) = a • (A + L u) + b • (A + L v) := by
          simp only [map_add, map_smul]
          calc
            A + (a • L u + b • L v) = (a + b) • A + (a • L u + b • L v) := by rw [hab, one_smul]
            _ = a • (A + L u) + b • (A + L v) := by rw [add_smul, smul_add, smul_add]; abel
        simp only [f]; rw [hcomb]; simp only [add_apply, smul_apply]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl⟩
    have hF_conv : ConvexOn ℝ Set.univ F := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      rw [Optimization.supEnvelope_le_iff (Φ := f) hS₁_ne hS₁_comp
        (((A + L _).continuous.comp continuous_subtype_val).norm.continuousOn)]
      intro z hz
      have h1 := (hconv_f z hz).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
      have hcont_u : ContinuousOn (fun w : ↥ℋ₁ ↦ f w u) S₁ :=
        ((A + L u).continuous.comp continuous_subtype_val).norm.continuousOn
      have hcont_v : ContinuousOn (fun w : ↥ℋ₁ ↦ f w v) S₁ :=
        ((A + L v).continuous.comp continuous_subtype_val).norm.continuousOn
      simp only [smul_eq_mul] at h1 ⊢
      nlinarith [Optimization.le_supEnvelope (Φ := f) hS₁_comp hcont_u hz,
        Optimization.le_supEnvelope (Φ := f) hS₁_comp hcont_v hz]
    have hF_global_min : ∀ lam : EuclideanSpace ℂ (Fin r), F 0 ≤ F lam := fun lam ↦ by
      rw [hF_zero]
      exact exists_orthog_witness_global_min A ℋ₁ L hAtt hOrtho
        (fun mu ↦ hmin (L mu) (hL_mem mu)) hS₁_ne hS₁_comp hF_conv hF_zero lam
    have h0_sub : (0 : EuclideanSpace ℂ (Fin r)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin r)))
          (fun lam ↦ (F lam : EReal)) 0 := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro lam; rw [innerₗ_apply_apply, inner_zero_right, add_zero]; exact hF_global_min lam
    have hcont_f : ∀ lam : EuclideanSpace ℂ (Fin r), ContinuousOn (fun z : ↥ℋ₁ ↦ f z lam) S₁ :=
      fun lam ↦ ((A + L lam).continuous.comp continuous_subtype_val).norm.continuousOn
    rw [subdifferential_innerₗ_sup_compact_continuous_eq_convexHull
      hS₁_ne hS₁_comp hconv_f hcont_f 0] at h0_sub
    let g_of : ↥ℋ₁ → EuclideanSpace ℂ (Fin r) := fun z ↦
      WithLp.toLp 2 (fun j : Fin r ↦
        (‖A‖⁻¹ : ℂ) * star ⟪A (z : ℋ), (b j : ℋ →L[ℂ] 𝒦) (z : ℋ)⟫_ℂ)
    have h0_mem_G : (0 : EuclideanSpace ℂ (Fin r)) ∈ convexHull ℝ (g_of '' S₁) := by
      refine convexHull_mono ?_ h0_sub
      intro u hu
      obtain ⟨z, hzAct, huSub⟩ := Set.mem_iUnion₂.mp hu
      obtain ⟨hzS₁, -⟩ := Optimization.mem_activeSupSet_iff.mp hzAct
      have hz_norm : ‖(z : ℋ)‖ = 1 := by simpa [S₁, mem_sphere_zero_iff_norm] using hzS₁
      exact ⟨z, hzS₁, (exists_orthog_witness_subdiff_eq A ℋ₁ hA_pos hAtt
        (fun j ↦ (b j : ℋ →L[ℂ] 𝒦)) z hz_norm u huSub).symm⟩
    obtain ⟨h, y_vec, t, hh1, hh_rank, hyG, ht_pos, ht_sum, ht_combo⟩ :=
      exists_caratheodory_pos_combo h0_mem_G
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ (Fin r)) = 2 * r := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin r)),
        Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    rw [hfinrank] at hh_rank
    choose z hzS₁ hz_eq using hyG
    have hzn (i : Fin h) : ‖(z i : ℋ)‖ = 1 := by
      simpa [S₁, mem_sphere_zero_iff_norm] using hzS₁ i
    have horth_raw : ∀ B ∈ 𝒲,
        ∑ i : Fin h, (t i : ℂ) * ⟪A (z i : ℋ), B (z i : ℋ)⟫_ℂ = 0 := by
      have hbasis_orth (j : Fin r) :
          ∑ i : Fin h, (t i : ℂ) * ⟪A (z i : ℋ), (b j : ℋ →L[ℂ] 𝒦) (z i : ℋ)⟫_ℂ = 0 := by
        have hcoord := congr_arg (fun w : EuclideanSpace ℂ (Fin r) ↦ w.ofLp j) ht_combo
        rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
        have hAnz : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
        have hmul := congr_arg (fun c : ℂ ↦ (‖A‖ : ℂ) * star c) hcoord
        simp only [star_zero, mul_zero, star_sum, Finset.mul_sum] at hmul
        refine Eq.trans ?_ hmul
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hz_eq i]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, g_of, star_mul',
          Complex.star_def, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
        field_simp [hAnz]
      intro B hB
      have hB_repr : B = ∑ j : Fin r, b.repr ⟨B, hB⟩ j • (b j : ℋ →L[ℂ] 𝒦) := by
        have h1 : ((∑ j : Fin r, b.repr ⟨B, hB⟩ j • b j : ↥𝒲) : ℋ →L[ℂ] 𝒦) = B :=
          congr_arg Subtype.val (b.sum_repr ⟨B, hB⟩)
        conv_lhs => rw [← h1]
        rw [Submodule.coe_sum]; rfl
      rw [hB_repr]
      simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hfactor : ∑ i : Fin h, (t i : ℂ) *
          (b.repr ⟨B, hB⟩ j * ⟪A (z i : ℋ), (b j : ℋ →L[ℂ] 𝒦) (z i : ℋ)⟫_ℂ) =
          b.repr ⟨B, hB⟩ j * ∑ i : Fin h,
            (t i : ℂ) * ⟪A (z i : ℋ), (b j : ℋ →L[ℂ] 𝒦) (z i : ℋ)⟫_ℂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, hbasis_orth j, mul_zero]
    obtain ⟨m, u, s, hm1, hm_le_h, hm_le_H1, hu_orth, hu_mem, hs_pos, hs_sum, hpair⟩ :=
      exists_orthonormal_combo_of_unit_combo ℋ₁ h (fun i ↦ (z i : ℋ)) t hh1
        (fun i ↦ (z i).2) hzn ht_pos ht_sum
    refine ⟨m, u, s, hm1, hm_le_h.trans hh_rank, hm_le_H1, hu_orth, fun j ↦ ?_, hs_pos, hs_sum,
      fun B hB ↦ (hpair A B).trans (horth_raw B hB)⟩
    have huAtt : u j ∈ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ = 1} := ⟨hu_mem j, hu_orth.1 j⟩
    rw [← hAtt] at huAtt
    exact ⟨hu_mem j, hu_orth.1 j, huAtt.2⟩
  · rintro ⟨h, x, t, _, _, _, _, hx_prop, ht_pos, ht_sum, horth⟩ B hB
    have hsq : ‖A‖ ^ 2 ≤ ‖A‖ * ‖A + B‖ := by
      have horth_re : ∑ i : Fin h, t i * (⟪A (x i), B (x i)⟫_ℂ).re = 0 := by
        have hre := congr_arg Complex.re (horth B hB)
        rw [Complex.zero_re, Complex.re_sum] at hre
        refine Eq.trans ?_ hre; refine Finset.sum_congr rfl fun i _ ↦ by simp
      calc
        ‖A‖ ^ 2 = ∑ i : Fin h, t i * ‖A‖ ^ 2 := by rw [← Finset.sum_mul, ht_sum, one_mul]
        _ = ∑ i : Fin h, t i * (⟪A (x i), A (x i)⟫_ℂ).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) (A (x i)), (hx_prop i).2.2]
        _ = ∑ i : Fin h, t i * (⟪A (x i), A (x i)⟫_ℂ).re +
            ∑ i : Fin h, t i * (⟪A (x i), B (x i)⟫_ℂ).re := by rw [horth_re, add_zero]
        _ = ∑ i : Fin h, t i * (⟪A (x i), (A + B) (x i)⟫_ℂ).re := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [add_apply, inner_add_right, Complex.add_re]; ring
        _ ≤ ∑ i : Fin h, t i * (‖A‖ * ‖A + B‖) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht_pos i).le
          calc
            (⟪A (x i), (A + B) (x i)⟫_ℂ).re ≤ ‖⟪A (x i), (A + B) (x i)⟫_ℂ‖ :=
              Complex.re_le_norm _
            _ ≤ ‖A (x i)‖ * ‖(A + B) (x i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖A‖ * (‖A + B‖ * ‖x i‖) := by
              rw [(hx_prop i).2.2]
              exact mul_le_mul_of_nonneg_left ((A + B).le_opNorm (x i)) (norm_nonneg A)
            _ = ‖A‖ * ‖A + B‖ := by rw [(hx_prop i).2.1, mul_one]
        _ = ‖A‖ * ‖A + B‖ := by rw [← Finset.sum_mul, ht_sum, one_mul]
    rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq hA_pos

/-! ### Unit-Sphere Clarification Counterexample and Nontrivial Witness -/

/-- **Unit-sphere clarification counterexample for the unnumbered Section 2 prose result**
(`Subdifferential_of_the_joint_numerical_radius.tex`, Section 2): for any
nonzero bounded operator `A : ℋ →L[ℂ] 𝒦` and any subspace `ℋ₁ : Submodule ℂ ℋ`, the unnormalized
norm-attaining set `{x : ℋ | ‖A x‖ = ‖A‖}` cannot equal the closed unit ball
`{x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ ≤ 1}`, since `0` belongs to the closed unit ball while
`‖A 0‖ = 0 ≠ ‖A‖`. -/
theorem normAttainingSet_ne_subspace_closedBall
    {ℋ 𝒦 : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (A : ℋ →L[ℂ] 𝒦) (hA : A ≠ 0) (ℋ₁ : Submodule ℂ ℋ) :
    {x : ℋ | ‖A x‖ = ‖A‖} ≠ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ ≤ 1} := by
  intro hEq
  have h0 : (0 : ℋ) ∈ {x : ℋ | x ∈ ℋ₁ ∧ ‖x‖ ≤ 1} := ⟨ℋ₁.zero_mem, by simp⟩
  rw [← hEq] at h0
  simp only [Set.mem_ofPred_eq, map_zero, norm_zero] at h0
  exact norm_ne_zero_iff.mpr hA h0.symm

/-- **Nontrivial witness for the unnumbered Section 2 Hilbert-space subspace orthogonality
result** on `EuclideanSpace ℂ (Fin 3)`: exhibits a nonzero
operator `A = diag(2, 2, 1)`, a proper nontrivial subspace `ℋ₁ = span{e₀, e₁}`, and a nontrivial
subspace `𝒲 = span{diag(1, -1, 0)}` satisfying all hypotheses of
`exists_orthog_witness_of_finiteDim_normAttaining` together with Birkhoff–James orthogonality
`∀ B ∈ 𝒲, ‖A‖ ≤ ‖A + B‖`. -/
theorem orthog_witness_fin3_nonvacuous :
    ∃ (A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (ℋ₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (𝒲 : Submodule ℂ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))),
      A ≠ 0 ∧ ℋ₁ ≠ ⊥ ∧ ℋ₁ ≠ ⊤ ∧ 𝒲 ≠ ⊥ ∧
      {x : EuclideanSpace ℂ (Fin 3) | ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖} =
        {x : EuclideanSpace ℂ (Fin 3) | x ∈ ℋ₁ ∧ ‖x‖ = 1} ∧
      ‖A.comp ℋ₁ᗮ.subtypeL‖ < ‖A‖ ∧
      (∀ B ∈ 𝒲, ‖A‖ ≤ ‖A + B‖) := by
  let A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then x.ofLp i else 2 * x.ofLp i)
        map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun c x ↦ by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let B₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2
          (fun i : Fin 3 ↦ if i = 0 then x.ofLp i else if i = 1 then -x.ofLp i else 0)
        map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun c x ↦ by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let ℋ₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ ({e0, e1} : Set _)
  let 𝒲 : Submodule ℂ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    Submodule.span ℂ ({B₀} : Set _)
  have hA0 (x : EuclideanSpace ℂ (Fin 3)) : (A x).ofLp 0 = 2 * x.ofLp 0 := rfl
  have hA1 (x : EuclideanSpace ℂ (Fin 3)) : (A x).ofLp 1 = 2 * x.ofLp 1 := rfl
  have hA2 (x : EuclideanSpace ℂ (Fin 3)) : (A x).ofLp 2 = x.ofLp 2 := rfl
  have hA_sq (x : EuclideanSpace ℂ (Fin 3)) :
      ‖A x‖ ^ 2 = 4 * ‖x‖ ^ 2 - 3 * ‖x.ofLp 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three, hA0, hA1, hA2, norm_mul, norm_mul, Complex.norm_ofNat]
    ring
  have hA_norm : ‖A‖ = 2 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound A zero_le_two fun x ↦ ?_
      have hsq : ‖A x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by rw [hA_sq]; nlinarith [sq_nonneg ‖x.ofLp 2‖]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg x))).mp hsq
    · have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      have hAe0 : ‖A e0‖ = 2 := by
        have hsq : ‖A e0‖ ^ 2 = 2 ^ 2 := by rw [hA_sq, he0_norm]; simp [e0]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp hsq
      calc
        (2 : ℝ) = ‖A e0‖ := hAe0.symm
        _ ≤ ‖A‖ * ‖e0‖ := A.le_opNorm e0
        _ = ‖A‖ := by rw [he0_norm, mul_one]
  have hmem_H1_iff (x : EuclideanSpace ℂ (Fin 3)) : x ∈ ℋ₁ ↔ x.ofLp 2 = 0 := by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hx
      rintro y (rfl | rfl) <;> simp [e0, e1]
    · intro hx2
      have hdecomp : x = x.ofLp 0 • e0 + x.ofLp 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1, hx2]
      rw [hdecomp]
      exact ℋ₁.add_mem (ℋ₁.smul_mem _ (Submodule.subset_span (by simp)))
        (ℋ₁.smul_mem _ (Submodule.subset_span (by simp)))
  refine ⟨A, ℋ₁, 𝒲, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at hA_norm; norm_num at hA_norm
  · intro h0
    have hmem : e0 ∈ ℋ₁ := Submodule.subset_span (by simp)
    have h := (Submodule.mem_bot ℂ).mp (h0 ▸ hmem)
    simpa [e0] using congr_arg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 0) h
  · intro h0; have h := (hmem_H1_iff e2).mp (h0 ▸ trivial); simp [e2] at h
  · intro h0
    have hmem : B₀ ∈ 𝒲 := Submodule.subset_span (by simp)
    have h := (Submodule.mem_bot ℂ).mp (h0 ▸ hmem)
    simpa [B₀, e0] using
      congr_arg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦ (T e0).ofLp 0) h
  · ext x
    simp only [Set.mem_ofPred_eq, hA_norm, hmem_H1_iff]
    refine ⟨fun ⟨hx1, hAx⟩ ↦ ⟨?_, hx1⟩, fun ⟨hx2, hx1⟩ ↦ ⟨hx1, ?_⟩⟩
    · have hsq : ‖A x‖ ^ 2 = 2 ^ 2 := by rw [hAx]
      rw [hA_sq, hx1] at hsq; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    · have hsq : ‖A x‖ ^ 2 = 2 ^ 2 := by rw [hA_sq, hx1, hx2]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp hsq
  · rw [hA_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_).trans_lt one_lt_two
    have hv_orth : ∀ u ∈ ℋ₁, ⟪u, (v : EuclideanSpace ℂ (Fin 3))⟫_ℂ = 0 := fun u hu ↦
      ℋ₁.inner_right_of_mem_orthogonal hu v.2
    have hv0 : (v : EuclideanSpace ℂ (Fin 3)).ofLp 0 = 0 := by
      have h0 := hv_orth e0 (Submodule.subset_span (by simp))
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h0; simpa [e0] using h0
    have hv1 : (v : EuclideanSpace ℂ (Fin 3)).ofLp 1 = 0 := by
      have h1 := hv_orth e1 (Submodule.subset_span (by simp))
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h1; simpa [e1] using h1
    have hAv_sq : ‖(A.comp ℋ₁ᗮ.subtypeL) v‖ ^ 2 = (1 * ‖v‖) ^ 2 := by
      change ‖A (v : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = (1 * ‖(v : EuclideanSpace ℂ (Fin 3))‖) ^ 2
      simp only [one_mul]
      rw [hA_sq, EuclideanSpace.norm_sq_eq (v : EuclideanSpace ℂ (Fin 3)), Fin.sum_univ_three,
        hv0, hv1]; simp; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg v))).mp hAv_sq.le
  · intro B hB
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton).mp hB
    rw [hA_norm]
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
    by_cases hre : 0 ≤ c.re
    · have h0 : ‖(A + c • B₀) e0‖ = ‖(2 : ℂ) + c‖ := by
        have hvec : (A + c • B₀) e0 = ((2 : ℂ) + c) • e0 := by
          ext i; fin_cases i <;> simp [A, B₀, e0, PiLp.single_apply]
        rw [hvec, norm_smul, he0_norm, mul_one]
      have hge2 : (2 : ℝ) ≤ ‖(2 : ℂ) + c‖ :=
        (show (2 : ℝ) ≤ ((2 : ℂ) + c).re by simp; linarith).trans (Complex.re_le_norm _)
      simpa [he0_norm] using (hge2.trans_eq h0.symm).trans ((A + c • B₀).le_opNorm e0)
    · push Not at hre
      have h1 : ‖(A + c • B₀) e1‖ = ‖(2 : ℂ) - c‖ := by
        have hvec : (A + c • B₀) e1 = ((2 : ℂ) - c) • e1 := by
          ext i; fin_cases i <;> simp [A, B₀, e1, PiLp.single_apply]; ring
        rw [hvec, norm_smul, he1_norm, mul_one]
      have hge2 : (2 : ℝ) ≤ ‖(2 : ℂ) - c‖ :=
        (show (2 : ℝ) ≤ ((2 : ℂ) - c).re by simp; linarith).trans (Complex.re_le_norm _)
      simpa [he1_norm] using (hge2.trans_eq h1.symm).trans ((A + c • B₀).le_opNorm e1)

end Papers.arxiv_2201_03055
end
