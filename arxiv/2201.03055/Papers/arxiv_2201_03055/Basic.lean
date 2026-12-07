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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Convex.Subdifferential
public import PaperLib.Analysis.InnerProductSpace.NumericalRange

/-!
# Joint Numerical Radius, Matrix Subdifferentials, and Rank-One Operators

This module establishes the foundational definitions and basic properties for the formalization
of Grover and Singla, *Subdifferential set of the joint numerical radius of a tuple of matrices*
(`arXiv:2201.03055v2`, `Subdifferential_of_the_joint_numerical_radius.tex`).

## Main declarations

- `Papers.arxiv_2201_03055.MatrixTuple`: the `ℓ²` space of `d`-tuples of `n × n` complex
  matrices equipped with the Frobenius inner product, with real inner product formula
  `real_inner_matrixTuple_eq_sum_re_trace`.
- `Papers.arxiv_2201_03055.matrixSubdifferential` and
  `Papers.arxiv_2201_03055.tupleSubdifferential`: real-linear subdifferentials of real-valued
  functions on complex matrices and matrix tuples, defined via `TauCeti.subdifferential`.
- `Papers.arxiv_2201_03055.jointNumericalRadius`: the joint numerical radius `ω(A)` of a
  `d`-tuple of `n × n` complex matrices, together with nonnegativity, absolute homogeneity,
  subadditivity, convexity, continuity, attainment on the unit sphere, definiteness, and the
  Baklouti–Feki double-sphere supremum representation.
- `Papers.arxiv_2201_03055.rankOneSelf`: the rank-one self-adjoint matrix `x xᴴ` associated to
  `x ∈ ℂⁿ`, together with its operator action and trace-pairing identities.

## Source correspondence

- `Subdifferential_of_the_joint_numerical_radius.tex` (Section 1, Introduction, and Section 2,
  Proofs, eq. (2.1)).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2201_03055

/-! ### Matrix Tuples and Subdifferentials -/

/-- A `d`-tuple of `n × n` complex matrices equipped with the `ℓ²` Frobenius Hilbert space
structure. -/
abbrev MatrixTuple (n d : ℕ) :=
  PiLp 2 (fun _ : Fin d ↦ Matrix (Fin n) (Fin n) ℂ)

/-- The real inner product on `MatrixTuple n d` equals `∑ k, Re trace((A k)ᴴ * B k)`. -/
theorem real_inner_matrixTuple_eq_sum_re_trace {n d : ℕ} (A B : MatrixTuple n d) :
    ⟪A, B⟫_ℝ = ∑ k : Fin d, (((A k)ᴴ * B k).trace).re := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp [Matrix.frobenius_inner_def, real_inner_eq_re_inner]

/-- The subdifferential of a real-valued function `f` on `m × n` complex matrices at `A` with
respect to the real Frobenius inner product. -/
@[expose] def matrixSubdifferential {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℂ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℂ) : Set (Matrix (Fin m) (Fin n) ℂ) :=
  @TauCeti.subdifferential _ _ _ InnerProductSpace.toNormedSpace.toModule _
    InnerProductSpace.toNormedSpace.toModule (innerₗ _) (fun M ↦ (f M : EReal)) A

/-- Unfolding lemma for `matrixSubdifferential`. -/
theorem matrixSubdifferential_def {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℂ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixSubdifferential f A =
      @TauCeti.subdifferential _ _ _ InnerProductSpace.toNormedSpace.toModule _
        InnerProductSpace.toNormedSpace.toModule (innerₗ _) (fun M ↦ (f M : EReal)) A :=
  rfl

/-- Membership in `matrixSubdifferential f A` is characterized by the trace subgradient
inequality `f A + Re trace((B - A)ᴴ * C) ≤ f B` for all `B`. -/
@[simp]
theorem mem_matrixSubdifferential_iff {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℂ → ℝ)
    (A C : Matrix (Fin m) (Fin n) ℂ) :
    C ∈ matrixSubdifferential f A ↔
      ∀ B : Matrix (Fin m) (Fin n) ℂ, f A + (((B - A)ᴴ * C).trace).re ≤ f B := by
  rw [matrixSubdifferential_def,
    @TauCeti.mem_subdifferential_coe_iff _ _ _ InnerProductSpace.toNormedSpace.toModule _
      InnerProductSpace.toNormedSpace.toModule (innerₗ _)]
  refine forall_congr' fun B ↦ ?_
  rw [innerₗ_apply_apply, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp [Matrix.frobenius_inner_def, real_inner_eq_re_inner]

/-- The subdifferential of a real-valued function `f` on `d`-tuples of `n × n` complex matrices
at `A` with respect to the real `ℓ²` Frobenius inner product. -/
@[expose] def tupleSubdifferential {n d : ℕ} (f : MatrixTuple n d → ℝ) (A : MatrixTuple n d) :
    Set (MatrixTuple n d) :=
  @TauCeti.subdifferential _ _ _ InnerProductSpace.toNormedSpace.toModule _
    InnerProductSpace.toNormedSpace.toModule (innerₗ _) (fun M ↦ (f M : EReal)) A

/-- Unfolding lemma for `tupleSubdifferential`. -/
theorem tupleSubdifferential_def {n d : ℕ} (f : MatrixTuple n d → ℝ) (A : MatrixTuple n d) :
    tupleSubdifferential f A =
      @TauCeti.subdifferential _ _ _ InnerProductSpace.toNormedSpace.toModule _
        InnerProductSpace.toNormedSpace.toModule (innerₗ _) (fun M ↦ (f M : EReal)) A :=
  rfl

/-- Membership in `tupleSubdifferential f A` is characterized by the summed trace subgradient
inequality `f A + ∑ k, Re trace(((B - A) k)ᴴ * C k) ≤ f B` for all `B`. -/
theorem mem_tupleSubdifferential_iff {n d : ℕ} (f : MatrixTuple n d → ℝ)
    (A C : MatrixTuple n d) :
    C ∈ tupleSubdifferential f A ↔
      ∀ B : MatrixTuple n d,
        f A + ∑ k : Fin d, ((((B - A) k)ᴴ * C k).trace).re ≤ f B := by
  rw [tupleSubdifferential_def,
    @TauCeti.mem_subdifferential_coe_iff _ _ _ InnerProductSpace.toNormedSpace.toModule _
      InnerProductSpace.toNormedSpace.toModule (innerₗ _)]
  refine forall_congr' fun B ↦ ?_
  rw [innerₗ_apply_apply, real_inner_matrixTuple_eq_sum_re_trace]

/-! ### Joint Numerical Radius -/

private noncomputable def quadFormTuple {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ ⟪x, (A k).toEuclideanLin x⟫_ℂ)

private lemma norm_quadFormTuple {n d : ℕ} (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖quadFormTuple A x‖ = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [quadFormTuple]

private lemma quadFormTuple_smul {n d : ℕ} (c : ℂ) (A : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    quadFormTuple (c • A) x = c • quadFormTuple A x := by
  ext k
  simp [quadFormTuple, inner_smul_right]

private lemma quadFormTuple_add {n d : ℕ} (A B : MatrixTuple n d)
    (x : EuclideanSpace ℂ (Fin n)) :
    quadFormTuple (A + B) x = quadFormTuple A x + quadFormTuple B x := by
  ext k
  simp [quadFormTuple, inner_add_right]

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

private lemma norm_quadFormTuple_le_norm {n d : ℕ} (A : MatrixTuple n d)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    ‖quadFormTuple A x‖ ≤ ‖A‖ := by
  have hsq : ‖quadFormTuple A x‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    calc
      ‖quadFormTuple A x‖ ^ 2 = ∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [quadFormTuple]
      _ ≤ ∑ k : Fin d, ‖A k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 : ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ≤ ‖A k‖ := by
          calc
            ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ≤ ‖x‖ * ‖(A k).toEuclideanLin x‖ :=
              norm_inner_le_norm _ _
            _ ≤ ‖x‖ * (‖A k‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le_frobenius (A k) x)
                (norm_nonneg x)
            _ = ‖A k‖ := by simp [hx]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖A‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg A)).mp hsq

private lemma continuous_quadFormTuple {n d : ℕ} (A : MatrixTuple n d) :
    Continuous (quadFormTuple A) := by
  have hcoord : Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
      fun k : Fin d ↦ ⟪x, (A k).toEuclideanLin x⟫_ℂ) :=
    continuous_pi fun k ↦
      continuous_id.inner (LinearMap.continuous_of_finiteDimensional (A k).toEuclideanLin)
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm.continuous.comp hcoord

/-- The *joint numerical radius* `ω(A)` of a `d`-tuple `A = (A₁, …, A_d)` of `n × n` complex
matrices, defined as `sup_{‖x‖ = 1} (∑ k, |⟪x, A_k x⟫|²)^{1/2}`. -/
@[expose] noncomputable def jointNumericalRadius {n d : ℕ} (A : MatrixTuple n d) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
    r = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2)}

/-- Unfolding lemma for `jointNumericalRadius`. -/
theorem jointNumericalRadius_def {n d : ℕ} (A : MatrixTuple n d) :
    jointNumericalRadius A =
      sSup {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
        r = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2)} :=
  rfl

private lemma bddAbove_jointNumericalRadius_set {n d : ℕ} (A : MatrixTuple n d) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      r = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2)} :=
  ⟨‖A‖, by
    rintro _ ⟨x, hx, rfl⟩
    rw [← norm_quadFormTuple]
    exact norm_quadFormTuple_le_norm A hx⟩

private lemma sqrt_sum_norm_inner_sq_le_jointNumericalRadius {n d : ℕ} (A : MatrixTuple n d)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) ≤ jointNumericalRadius A :=
  le_csSup (bddAbove_jointNumericalRadius_set A) ⟨x, hx, rfl⟩

/-- The joint numerical radius is nonnegative. -/
theorem jointNumericalRadius_nonneg {n d : ℕ} (A : MatrixTuple n d) :
    0 ≤ jointNumericalRadius A :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact Real.sqrt_nonneg _)

/-- For `0 ≤ c`, `jointNumericalRadius A ≤ c` iff `(∑ k, ‖⟪x, A_k x⟫‖²)^{1/2} ≤ c` for all
unit vectors `x`. -/
theorem jointNumericalRadius_le_iff {n d : ℕ} {A : MatrixTuple n d} {c : ℝ} (hc : 0 ≤ c) :
    jointNumericalRadius A ≤ c ↔
      ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 →
        Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) ≤ c := by
  refine ⟨fun h x hx ↦ (sqrt_sum_norm_inner_sq_le_jointNumericalRadius A hx).trans h,
    fun h ↦ Real.sSup_le ?_ hc⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- The joint numerical radius is bounded above by the `ℓ²` Frobenius norm. -/
theorem jointNumericalRadius_le_norm {n d : ℕ} (A : MatrixTuple n d) :
    jointNumericalRadius A ≤ ‖A‖ :=
  (jointNumericalRadius_le_iff (norm_nonneg A)).mpr fun _ hx ↦
    (norm_quadFormTuple A _).symm.trans_le (norm_quadFormTuple_le_norm A hx)

/-- The zero matrix tuple has joint numerical radius `0`. -/
@[simp]
theorem jointNumericalRadius_zero {n d : ℕ} :
    jointNumericalRadius (0 : MatrixTuple n d) = 0 :=
  le_antisymm ((jointNumericalRadius_le_norm 0).trans (by simp))
    (jointNumericalRadius_nonneg 0)

/-- Complex scalar homogeneity of the joint numerical radius:
`jointNumericalRadius (c • A) = ‖c‖ * jointNumericalRadius A`. -/
theorem jointNumericalRadius_smul {n d : ℕ} (c : ℂ) (A : MatrixTuple n d) :
    jointNumericalRadius (c • A) = ‖c‖ * jointNumericalRadius A := by
  have hle : ∀ (a : ℂ) (B : MatrixTuple n d),
      jointNumericalRadius (a • B) ≤ ‖a‖ * jointNumericalRadius B := by
    intro a B
    rw [jointNumericalRadius_le_iff (mul_nonneg (norm_nonneg a) (jointNumericalRadius_nonneg B))]
    intro x hx
    rw [← norm_quadFormTuple, quadFormTuple_smul, norm_smul, norm_quadFormTuple]
    exact mul_le_mul_of_nonneg_left
      (sqrt_sum_norm_inner_sq_le_jointNumericalRadius B hx) (norm_nonneg a)
  refine le_antisymm (hle c A) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hinv := hle c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Real scalar homogeneity of the joint numerical radius:
`jointNumericalRadius (r • A) = |r| * jointNumericalRadius A`. -/
theorem jointNumericalRadius_real_smul {n d : ℕ} (r : ℝ) (A : MatrixTuple n d) :
    jointNumericalRadius (r • A) = |r| * jointNumericalRadius A := by
  have hsmul : (r • A : MatrixTuple n d) = (r : ℂ) • A := by
    ext k i j
    simp [Complex.real_smul]
  rw [hsmul, jointNumericalRadius_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Subadditivity (triangle inequality) of the joint numerical radius. -/
theorem jointNumericalRadius_add_le {n d : ℕ} (A B : MatrixTuple n d) :
    jointNumericalRadius (A + B) ≤ jointNumericalRadius A + jointNumericalRadius B := by
  rw [jointNumericalRadius_le_iff
    (add_nonneg (jointNumericalRadius_nonneg A) (jointNumericalRadius_nonneg B))]
  intro x hx
  rw [← norm_quadFormTuple, quadFormTuple_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_quadFormTuple, norm_quadFormTuple]
  exact add_le_add (sqrt_sum_norm_inner_sq_le_jointNumericalRadius A hx)
    (sqrt_sum_norm_inner_sq_le_jointNumericalRadius B hx)

/-- The joint numerical radius is convex on `MatrixTuple n d`. -/
theorem convexOn_jointNumericalRadius {n d : ℕ} :
    ConvexOn ℝ Set.univ (jointNumericalRadius (n := n) (d := d)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc
    jointNumericalRadius (a • A + b • B) ≤
        jointNumericalRadius (a • A) + jointNumericalRadius (b • B) :=
      jointNumericalRadius_add_le _ _
    _ = |a| * jointNumericalRadius A + |b| * jointNumericalRadius B := by
      rw [jointNumericalRadius_real_smul, jointNumericalRadius_real_smul]
    _ = a * jointNumericalRadius A + b * jointNumericalRadius B := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- The joint numerical radius is continuous on `MatrixTuple n d`. -/
theorem continuous_jointNumericalRadius {n d : ℕ} :
    Continuous (jointNumericalRadius (n := n) (d := d)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun A B ↦ ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have h1 : jointNumericalRadius A ≤ jointNumericalRadius B + ‖A - B‖ := by
    have hAB : A = B + (A - B) := (add_sub_cancel B A).symm
    calc
      jointNumericalRadius A = jointNumericalRadius (B + (A - B)) := by rw [← hAB]
      _ ≤ jointNumericalRadius B + jointNumericalRadius (A - B) :=
        jointNumericalRadius_add_le _ _
      _ ≤ jointNumericalRadius B + ‖A - B‖ := by
        gcongr
        exact jointNumericalRadius_le_norm _
  have h2 : jointNumericalRadius B ≤ jointNumericalRadius A + ‖A - B‖ := by
    have hBA : B = A + (B - A) := (add_sub_cancel A B).symm
    calc
      jointNumericalRadius B = jointNumericalRadius (A + (B - A)) := by rw [← hBA]
      _ ≤ jointNumericalRadius A + jointNumericalRadius (B - A) :=
        jointNumericalRadius_add_le _ _
      _ ≤ jointNumericalRadius A + ‖B - A‖ := by
        gcongr
        exact jointNumericalRadius_le_norm _
      _ = jointNumericalRadius A + ‖A - B‖ := by rw [norm_sub_rev]
  constructor <;> linarith

/-- When `n ≥ 1`, the supremum defining `jointNumericalRadius A` is attained at a unit
vector `x ∈ ℂⁿ`. -/
theorem exists_norm_eq_one_jointNumericalRadius_eq {n d : ℕ} [NeZero n]
    (A : MatrixTuple n d) :
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
      Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) = jointNumericalRadius A := by
  let S : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp [S, PiLp.norm_single]
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hcont : ContinuousOn (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖quadFormTuple A x‖) S :=
    (continuous_norm.comp (continuous_quadFormTuple A)).continuousOn
  obtain ⟨x, hxS, hxMax⟩ := hS_comp.exists_isMaxOn hS_ne hcont
  have hx : ‖x‖ = 1 := by simpa [S] using hxS
  refine ⟨x, hx, le_antisymm (sqrt_sum_norm_inner_sq_le_jointNumericalRadius A hx) ?_⟩
  refine (jointNumericalRadius_le_iff (Real.sqrt_nonneg _)).mpr fun y hy ↦ ?_
  have hyS : y ∈ S := by simpa [S] using hy
  rw [← norm_quadFormTuple, ← norm_quadFormTuple]
  exact hxMax hyS

/-- `jointNumericalRadius A = 0` if and only if `A = 0`. -/
@[simp]
theorem jointNumericalRadius_eq_zero_iff {n d : ℕ} (A : MatrixTuple n d) :
    jointNumericalRadius A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hA ↦ by simp [hA]⟩
  refine PiLp.ext fun k ↦ ?_
  suffices hlin : (A k).toEuclideanLin = 0 by
    exact Matrix.toEuclideanLin.injective (hlin.trans (map_zero Matrix.toEuclideanLin).symm)
  suffices hclm : (A k).toEuclideanLin.toContinuousLinearMap = 0 by
    exact LinearMap.ext fun v ↦ DFunLike.congr_fun hclm v
  rw [← ContinuousLinearMap.numericalRadius_eq_zero_iff]
  refine le_antisymm ?_ (ContinuousLinearMap.numericalRadius_nonneg _)
  rw [ContinuousLinearMap.numericalRadius_le_iff le_rfl]
  intro x hx
  have hle : ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ≤
      Real.sqrt (∑ j : Fin d, ‖⟪x, (A j).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
    have hsq : ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2 ≤
        ∑ j : Fin d, ‖⟪x, (A j).toEuclideanLin x⟫_ℂ‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖⟪x, (A j).toEuclideanLin x⟫_ℂ‖)
        (Finset.mem_univ k)
    exact Real.le_sqrt_of_sq_le hsq
  exact hle.trans ((sqrt_sum_norm_inner_sq_le_jointNumericalRadius A hx).trans h0.le)

/-- Baklouti–Feki double-sphere supremum representation of the joint numerical radius: for
`n ≥ 1` and `d ≥ 1`,
`ω(A) = sup { ‖∑ k, λ_k ⟪x, A_k x⟫‖ : ‖x‖ = 1, ‖λ‖ = 1 }`. -/
theorem jointNumericalRadius_eq_sSup_sphere_sum {n d : ℕ} [NeZero n] [NeZero d]
    (A : MatrixTuple n d) :
    jointNumericalRadius A =
      sSup {r : ℝ | ∃ (x : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin d)),
        ‖x‖ = 1 ∧ ‖lam‖ = 1 ∧ r = ‖∑ k : Fin d, lam k * ⟪x, (A k).toEuclideanLin x⟫_ℂ‖} := by
  let S := {r : ℝ | ∃ (x : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin d)),
    ‖x‖ = 1 ∧ ‖lam‖ = 1 ∧ r = ‖∑ k : Fin d, lam k * ⟪x, (A k).toEuclideanLin x⟫_ℂ‖}
  have hS_ne : S.Nonempty := by
    refine ⟨_, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, ?_, ?_, rfl⟩
    · simp [PiLp.norm_single]
    · simp [PiLp.norm_single]
  have hinner_eq : ∀ (x : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin d)),
      ⟪WithLp.toLp 2 (fun k : Fin d ↦ star ⟪x, (A k).toEuclideanLin x⟫_ℂ), lam⟫_ℂ =
        ∑ k : Fin d, lam k * ⟪x, (A k).toEuclideanLin x⟫_ℂ := by
    intro x lam
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply', starRingEnd_apply, star_star]
    ring
  have hnorm_v : ∀ x : EuclideanSpace ℂ (Fin n),
      ‖WithLp.toLp 2 (fun k : Fin d ↦ star ⟪x, (A k).toEuclideanLin x⟫_ℂ)‖ =
        Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    simp [norm_inner_symm]
  have hBdd : BddAbove S := by
    refine ⟨jointNumericalRadius A, ?_⟩
    rintro _ ⟨x, lam, hx, hlam, rfl⟩
    let v : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 (fun k : Fin d ↦ star ⟪x, (A k).toEuclideanLin x⟫_ℂ)
    calc
      ‖∑ k : Fin d, lam k * ⟪x, (A k).toEuclideanLin x⟫_ℂ‖ = ‖⟪v, lam⟫_ℂ‖ := by
        rw [hinner_eq]
      _ ≤ ‖v‖ * ‖lam‖ := norm_inner_le_norm v lam
      _ = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
        rw [hnorm_v, hlam, mul_one]
      _ ≤ jointNumericalRadius A := sqrt_sum_norm_inner_sq_le_jointNumericalRadius A hx
  refine le_antisymm ?_ (Real.sSup_le ?_ (jointNumericalRadius_nonneg A))
  · obtain ⟨x, hx, hxEq⟩ := exists_norm_eq_one_jointNumericalRadius_eq A
    let v : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 (fun k : Fin d ↦ star ⟪x, (A k).toEuclideanLin x⟫_ℂ)
    have hv : ‖v‖ = jointNumericalRadius A := (hnorm_v x).trans hxEq
    by_cases hv0 : v = 0
    · rw [← hv, hv0, norm_zero]
      exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _)
    · let lam : EuclideanSpace ℂ (Fin d) := ((‖v‖ : ℂ)⁻¹) • v
      have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      have hlam : ‖lam‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ hv_ne]
      have hval :
          ‖∑ k : Fin d, lam k * ⟪x, (A k).toEuclideanLin x⟫_ℂ‖ = jointNumericalRadius A := by
        rw [← hinner_eq, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_norm, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_ne, one_mul, hv]
      rw [← hval]
      exact le_csSup hBdd ⟨x, lam, hx, hlam, rfl⟩
  · rintro r ⟨x, lam, hx, hlam, rfl⟩
    let v : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 (fun k : Fin d ↦ star ⟪x, (A k).toEuclideanLin x⟫_ℂ)
    calc
      ‖∑ k : Fin d, lam k * ⟪x, (A k).toEuclideanLin x⟫_ℂ‖ = ‖⟪v, lam⟫_ℂ‖ := by
        rw [hinner_eq]
      _ ≤ ‖v‖ * ‖lam‖ := norm_inner_le_norm v lam
      _ = Real.sqrt (∑ k : Fin d, ‖⟪x, (A k).toEuclideanLin x⟫_ℂ‖ ^ 2) := by
        rw [hnorm_v, hlam, mul_one]
      _ ≤ jointNumericalRadius A := sqrt_sum_norm_inner_sq_le_jointNumericalRadius A hx

/-! ### Rank-One Self-Adjoint Operators -/

/-- The rank-one operator `y ↦ ⟪x, y⟫_ℂ • x` on `ℂⁿ`, represented as the outer product matrix
`x xᴴ`. -/
@[expose] def rankOneSelf {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec x.ofLp (star x.ofLp)

/-- Unfolding lemma for `rankOneSelf`. -/
theorem rankOneSelf_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    rankOneSelf x = Matrix.vecMulVec x.ofLp (star x.ofLp) :=
  rfl

/-- Applying `(rankOneSelf x).toEuclideanLin` to `y` yields `⟪x, y⟫_ℂ • x`. -/
theorem rankOneSelf_toEuclideanLin_apply {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    (rankOneSelf x).toEuclideanLin y = ⟪x, y⟫_ℂ • x := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneSelf_def,
    Matrix.vecMulVec_apply, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply', starRingEnd_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The matrix `rankOneSelf x` is Hermitian (`(rankOneSelf x)ᴴ = rankOneSelf x`). -/
@[simp]
theorem rankOneSelf_conjTranspose {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (rankOneSelf x)ᴴ = rankOneSelf x := by
  ext i j
  simp [rankOneSelf_def, Matrix.vecMulVec_apply, mul_comm]

/-- The trace pairing `trace((rankOneSelf x)ᴴ * C)` equals `⟪x, C x⟫_ℂ`. -/
theorem trace_rankOneSelf_conjTranspose_mul {n : ℕ} (x : EuclideanSpace ℂ (Fin n))
    (C : Matrix (Fin n) (Fin n) ℂ) :
    ((rankOneSelf x)ᴴ * C).trace = ⟪x, C.toEuclideanLin x⟫_ℂ := by
  rw [rankOneSelf_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneSelf_def,
    Matrix.vecMulVec_apply, Pi.star_apply, PiLp.inner_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply', starRingEnd_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `α : ℂ`, `Re trace((α • rankOneSelf x)ᴴ * C) = Re(star α * ⟪x, C x⟫_ℂ)`. -/
theorem re_trace_smul_rankOneSelf_conjTranspose_mul {n : ℕ} (α : ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (C : Matrix (Fin n) (Fin n) ℂ) :
    (((α • rankOneSelf x)ᴴ * C).trace).re = (star α * ⟪x, C.toEuclideanLin x⟫_ℂ).re := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    trace_rankOneSelf_conjTranspose_mul]

end Papers.arxiv_2201_03055
