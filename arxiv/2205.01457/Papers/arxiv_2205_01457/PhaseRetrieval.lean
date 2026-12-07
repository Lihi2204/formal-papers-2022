module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v2),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01457.QuadraticSaddle

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Phase Retrieval Proximal Oracles and Sherman–Morrison Reduction

Formalization of the single-sample phase retrieval loss `x ↦ |⟪a, x⟫ ^ 2 - y|` as a
convex-Lipschitz-onto-quadratic composition, its rank-one spectral dichotomy and step-size
convexity criterion `2 * η * ‖a‖ ^ 2 < 1`, the linear-time Sherman–Morrison univariate dual
oracles (`phaseRetrievalSolveSystem`, `phaseRetrievalDualEval`, `phaseRetrievalDualDeriv`), and
end-to-end dual attainment and unique primal proximal recovery, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### Phase retrieval model and convex-Lipschitz-onto-quadratic representation -/

section PhaseRetrievalModel

variable {d : ℕ}

/-- Symmetric rank-one matrix `2 • (a aᵀ)` representing the quadratic part of phase retrieval. -/
def phaseRetrievalMat (a : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • Matrix.vecMulVec a.ofLp a.ofLp

/-- Defining formula for `phaseRetrievalMat`. -/
theorem phaseRetrievalMat_def (a : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalMat a = (2 : ℝ) • Matrix.vecMulVec a.ofLp a.ofLp := by rfl

/-- Entrywise evaluation formula for `phaseRetrievalMat`. -/
@[simp] theorem phaseRetrievalMat_apply (a : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    phaseRetrievalMat a i j = 2 * a i * a j := by
  simp [phaseRetrievalMat, Matrix.vecMulVec_apply, mul_assoc]

/-- Single-sample phase retrieval loss `x ↦ |⟪a, x⟫ ^ 2 - y|`. -/
def phaseRetrievalLoss (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |⟪a, x⟫ ^ 2 - y|

/-- Unapplied defining formula for `phaseRetrievalLoss`. -/
theorem phaseRetrievalLoss_def (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    phaseRetrievalLoss a y = fun x ↦ |⟪a, x⟫ ^ 2 - y| := by rfl

/-- Pointwise evaluation formula for `phaseRetrievalLoss`. -/
@[simp] theorem phaseRetrievalLoss_apply (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalLoss a y x = |⟪a, x⟫ ^ 2 - y| := by rfl

/-- Action of `(phaseRetrievalMat a).toEuclideanLin` on any vector `x`. -/
@[simp] theorem phaseRetrievalMat_toEuclideanLin_apply (a x : EuclideanSpace ℝ (Fin d)) :
    (phaseRetrievalMat a).toEuclideanLin x = (2 * ⟪a, x⟫) • a := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, phaseRetrievalMat_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ j : Fin d, 2 * a i * a j * x j) =
      2 * (∑ j : Fin d, x j * a j) * a i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsum

/-- Quadratic form identity: `quadForm (phaseRetrievalMat a) 0 (-y) x = ⟪a, x⟫ ^ 2 - y`. -/
theorem quadForm_phaseRetrievalMat (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (phaseRetrievalMat a) 0 (-y) x = ⟪a, x⟫ ^ 2 - y := by
  rw [quadForm_apply, phaseRetrievalMat_toEuclideanLin_apply, real_inner_smul_right,
    inner_zero_left, real_inner_comm x a]
  ring

/-- Composition identity: `phaseRetrievalLoss` equals `absLoss` composed with `quadForm`. -/
theorem phaseRetrievalLoss_eq_absLoss_quadForm (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalLoss a y x = absLoss (quadForm (phaseRetrievalMat a) 0 (-y) x) := by
  rw [quadForm_phaseRetrievalMat, absLoss_apply, phaseRetrievalLoss_apply]

end PhaseRetrievalModel

/-! ### Symmetry, rank-one eigenvalue dichotomy, and step-size convexity bound -/

section SpectralAndStepSize

variable {d : ℕ}

/-- `phaseRetrievalMat a` is symmetric. -/
theorem isSymm_phaseRetrievalMat (a : EuclideanSpace ℝ (Fin d)) :
    (phaseRetrievalMat a).IsSymm := by
  ext i j; simp; ring

/-- `phaseRetrievalMat a` is Hermitian (real symmetric). -/
theorem isHermitian_phaseRetrievalMat (a : EuclideanSpace ℝ (Fin d)) :
    (phaseRetrievalMat a).IsHermitian := by
  simpa [Matrix.IsHermitian] using (isSymm_phaseRetrievalMat a).eq

/-- `a` lies in the `2 * ‖a‖ ^ 2`-eigenspace of `phaseRetrievalMat a`. -/
theorem phaseRetrievalMat_toEuclideanLin_self (a : EuclideanSpace ℝ (Fin d)) :
    (phaseRetrievalMat a).toEuclideanLin a = (2 * ‖a‖ ^ 2) • a := by
  rw [phaseRetrievalMat_toEuclideanLin_apply, real_inner_self_eq_norm_sq]

/-- Any vector orthogonal to `a` lies in the kernel of `phaseRetrievalMat a`. -/
theorem phaseRetrievalMat_toEuclideanLin_of_inner_eq_zero {a v : EuclideanSpace ℝ (Fin d)}
    (hv : ⟪a, v⟫ = 0) :
    (phaseRetrievalMat a).toEuclideanLin v = 0 := by
  rw [phaseRetrievalMat_toEuclideanLin_apply, hv, mul_zero, zero_smul]

private lemma eigenvector_phaseRetrievalMat_eq (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((isHermitian_phaseRetrievalMat a).eigenvalues i) •
        (isHermitian_phaseRetrievalMat a).eigenvectorBasis i =
      (2 * ⟪a, (isHermitian_phaseRetrievalMat a).eigenvectorBasis i⟫) • a := by
  let hA := isHermitian_phaseRetrievalMat a
  have hmul : (phaseRetrievalMat a).toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i) • hA.eigenvectorBasis i := by
    ext k; exact congrFun (hA.mulVec_eigenvectorBasis i) k
  rw [← hmul, phaseRetrievalMat_toEuclideanLin_apply]

/-- Exact eigenvalue dichotomy: every eigenvalue of `phaseRetrievalMat a` is either `0` or
`2 * ‖a‖ ^ 2`. -/
theorem eigenvalues_phaseRetrievalMat_eq_zero_or (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (isHermitian_phaseRetrievalMat a).eigenvalues i = 0 ∨
      (isHermitian_phaseRetrievalMat a).eigenvalues i = 2 * ‖a‖ ^ 2 := by
  let hA := isHermitian_phaseRetrievalMat a
  let v := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have heq := eigenvector_phaseRetrievalMat_eq a i
  by_cases hinner : ⟪a, v⟫ = 0
  · left
    rw [hinner, mul_zero, zero_smul] at heq
    exact (smul_eq_zero.1 heq).resolve_right hv_ne
  · right
    have hip := congrArg (fun w ↦ ⟪a, w⟫) heq
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at hip
    exact mul_right_cancel₀ hinner (by linarith)

/-- When `a ≠ 0`, there is a unique index `i : Fin d` whose eigenvalue equals `2 * ‖a‖ ^ 2`
(with all remaining eigenvalues equal to `0`). -/
theorem existsUnique_eigenvalues_phaseRetrievalMat_eq {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ≠ 0) :
    ∃! i : Fin d, (isHermitian_phaseRetrievalMat a).eigenvalues i = 2 * ‖a‖ ^ 2 := by
  let hA := isHermitian_phaseRetrievalMat a
  have ha_pos : 0 < 2 * ‖a‖ ^ 2 := mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.2 ha))
  have hex_inner : ∃ i : Fin d, ⟪a, hA.eigenvectorBasis i⟫ ≠ 0 := by
    by_contra! hall
    have hnorm := hA.eigenvectorBasis.sum_sq_inner_right a
    have h0 : ∑ i : Fin d, ⟪hA.eigenvectorBasis i, a⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_comm, hall i]; norm_num
    exact ha (norm_eq_zero.1 (sq_eq_zero_iff.1 (hnorm.symm.trans h0)))
  obtain ⟨i₀, hi₀⟩ := hex_inner
  have hi₀_ev : hA.eigenvalues i₀ = 2 * ‖a‖ ^ 2 := by
    have hip := congrArg (fun w ↦ ⟪a, w⟫) (eigenvector_phaseRetrievalMat_eq a i₀)
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at hip
    exact mul_right_cancel₀ hi₀ (by linarith)
  refine ⟨i₀, hi₀_ev, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  have hj_eq := eigenvector_phaseRetrievalMat_eq a j
  rw [hj] at hj_eq
  have hj_norm : ‖hA.eigenvectorBasis j‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  have hj_inner_ne : ⟪a, hA.eigenvectorBasis j⟫ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_smul] at hj_eq
    have hv0 := (smul_eq_zero.1 hj_eq).resolve_left ha_pos.ne'
    rw [hv0, norm_zero] at hj_norm; norm_num at hj_norm
  have horth : ⟪hA.eigenvectorBasis i₀, (2 * ‖a‖ ^ 2) • hA.eigenvectorBasis j⟫ = 0 := by
    rw [real_inner_smul_right, hA.eigenvectorBasis.orthonormal.2 (Ne.symm hne), mul_zero]
  rw [hj_eq, real_inner_smul_right, real_inner_comm a (hA.eigenvectorBasis i₀)] at horth
  exact mul_ne_zero (mul_ne_zero two_ne_zero hj_inner_ne) hi₀ horth

/-- When `a ≠ 0`, `2 * ‖a‖ ^ 2` is attained as an eigenvalue of `phaseRetrievalMat a`. -/
theorem exists_eigenvalues_phaseRetrievalMat_eq {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ∃ i : Fin d, (isHermitian_phaseRetrievalMat a).eigenvalues i = 2 * ‖a‖ ^ 2 :=
  let ⟨i, hi, _⟩ := existsUnique_eigenvalues_phaseRetrievalMat_eq ha; ⟨i, hi⟩

/-- Every eigenvalue of `phaseRetrievalMat a` is nonnegative. -/
theorem eigenvalues_phaseRetrievalMat_nonneg (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ (isHermitian_phaseRetrievalMat a).eigenvalues i := by
  rcases eigenvalues_phaseRetrievalMat_eq_zero_or a i with h0 | h2
  · rw [h0]
  · rw [h2]; positivity

/-- Spectral radius bound: `|λ_i| ≤ 2 * ‖a‖ ^ 2` for every eigenvalue of `phaseRetrievalMat a`. -/
theorem abs_eigenvalues_phaseRetrievalMat_le (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(isHermitian_phaseRetrievalMat a).eigenvalues i| ≤ 2 * ‖a‖ ^ 2 := by
  rw [abs_of_nonneg (eigenvalues_phaseRetrievalMat_nonneg a i)]
  rcases eigenvalues_phaseRetrievalMat_eq_zero_or a i with h0 | h2
  · rw [h0]; positivity
  · rw [h2]

/-- Equivalence between the uniform step-size condition `2 * η * ‖a‖ ^ 2 < 1` and
`η < 1 / (2 * ‖a‖ ^ 2)` when `a ≠ 0`. -/
theorem phaseRetrieval_step_bound_iff_lt_div {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    (η : ℝ) :
    2 * η * ‖a‖ ^ 2 < 1 ↔ η < 1 / (2 * ‖a‖ ^ 2) := by
  have hpos : 0 < 2 * ‖a‖ ^ 2 := mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.2 ha))
  rw [lt_div_iff₀ hpos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Step-size strict convexity criterion: if `0 < η` and `2 * η * ‖a‖ ^ 2 < 1`, then for all
`s ∈ Set.Icc (-1 : ℝ) 1`, `0 < 1 + 2 * η * s * ‖a‖ ^ 2`, `s • phaseRetrievalMat a + η⁻¹ • 1` is
positive definite, and `x ↦ quadSaddleReal (absLoss ·) (phaseRetrievalMat a) 0 xₜ (-y) η x s` is
strictly convex on `Set.univ`. -/
theorem phaseRetrieval_posDef_and_strictConvexOn (a xₜ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : 2 * η * ‖a‖ ^ 2 < 1) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + 2 * η * s * ‖a‖ ^ 2 ∧
      (s • phaseRetrievalMat a + η⁻¹ • 1).PosDef ∧
      StrictConvexOn ℝ Set.univ (fun x ↦
        quadSaddleReal (fun z ↦ (absLoss z : EReal)) (phaseRetrievalMat a) 0 xₜ (-y) η x s) := by
  have hd_pos : 0 < 1 + 2 * η * s * ‖a‖ ^ 2 := by
    have habs : |2 * η * s * ‖a‖ ^ 2| ≤ 2 * η * ‖a‖ ^ 2 := by
      calc |2 * η * s * ‖a‖ ^ 2|
          = (2 * η * ‖a‖ ^ 2) * |s| := by
            rw [show 2 * η * s * ‖a‖ ^ 2 = (2 * η * ‖a‖ ^ 2) * s by ring, abs_mul,
              abs_of_nonneg (by positivity)]
        _ ≤ (2 * η * ‖a‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (abs_le.2 hs) (by positivity)
        _ = 2 * η * ‖a‖ ^ 2 := mul_one _
    linarith [neg_abs_le (2 * η * s * ‖a‖ ^ 2)]
  have hbound : ∀ i : Fin d, η * 1 * |(isHermitian_phaseRetrievalMat a).eigenvalues i| < 1 :=
    fun i ↦ by
      have hle := mul_le_mul_of_nonneg_left (abs_eigenvalues_phaseRetrievalMat_le a i) hη.le
      linarith
  obtain ⟨hp, hsc⟩ := posDef_and_strictConvexOn_of_mem_Icc (fun z ↦ (absLoss z : EReal))
    (isHermitian_phaseRetrievalMat a) 0 xₜ (-y) hη hbound hs
  exact ⟨hd_pos, hp, hsc⟩

end SpectralAndStepSize

/-! ### Sherman–Morrison inversion and linear-time univariate dual oracles -/

section ShermanMorrisonOracles

variable {d : ℕ}

private lemma isUnit_inv_smul_one {η : ℝ} (hη : η ≠ 0) :
    IsUnit (η⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨⟨η⁻¹ • 1, η • 1,
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hη,
      one_smul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hη,
      one_smul]⟩, rfl⟩

private lemma inv_inv_smul_one {η : ℝ} (hη : η ≠ 0) :
    (η⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = η • 1 :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hη, one_smul])

private lemma phaseRetrieval_shifted_eq_add_smul (a : EuclideanSpace ℝ (Fin d)) (η s : ℝ) :
    s • phaseRetrievalMat a + η⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      η⁻¹ • 1 + (2 * s) • Matrix.vecMulVec a.ofLp a.ofLp := by
  rw [phaseRetrievalMat_def, smul_smul, add_comm, mul_comm s 2]

private lemma phaseRetrieval_capacitance_scalar (a : EuclideanSpace ℝ (Fin d)) {η : ℝ}
    (hη : η ≠ 0) (s : ℝ) :
    1 + (2 * s) * (a.ofLp ⬝ᵥ ((η⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ a.ofLp)) =
      1 + 2 * η * s * ‖a‖ ^ 2 := by
  rw [inv_inv_smul_one hη, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : a.ofLp ⬝ᵥ a.ofLp = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]
  rw [hdot]; ring

/-- Sherman–Morrison invertibility of `s • phaseRetrievalMat a + η⁻¹ • 1` when `η ≠ 0` and
`1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0`. -/
theorem isUnit_phaseRetrieval_shifted (a : EuclideanSpace ℝ (Fin d)) {η s : ℝ}
    (hη : η ≠ 0) (hd : 1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0) :
    IsUnit (s • phaseRetrievalMat a + η⁻¹ • 1) := by
  rw [phaseRetrieval_shifted_eq_add_smul,
    Matrix.sherman_morrison_isUnit_add_smul_iff (isUnit_inv_smul_one hη),
    phaseRetrieval_capacitance_scalar a hη s]
  exact hd

/-- Explicit Sherman–Morrison matrix inverse formula for `s • phaseRetrievalMat a + η⁻¹ • 1`. -/
theorem inv_phaseRetrieval_shifted (a : EuclideanSpace ℝ (Fin d)) {η s : ℝ}
    (hη : η ≠ 0) (hd : 1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0) :
    (s • phaseRetrievalMat a + η⁻¹ • 1)⁻¹ =
      η • 1 - ((2 * s * η ^ 2) / (1 + 2 * η * s * ‖a‖ ^ 2)) •
        Matrix.vecMulVec a.ofLp a.ofLp := by
  have hd' : 1 + (2 * s) * (a.ofLp ⬝ᵥ ((η⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ a.ofLp)) ≠
      0 := by rwa [phaseRetrieval_capacitance_scalar a hη s]
  rw [phaseRetrieval_shifted_eq_add_smul,
    Matrix.sherman_morrison_inv_add_smul_vecMulVec (isUnit_inv_smul_one hη) (2 * s) hd',
    phaseRetrieval_capacitance_scalar a hη s, inv_inv_smul_one hη]
  congr 1; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply]
  ring

/-- Linear-time action of `(s • phaseRetrievalMat a + η⁻¹ • 1)⁻¹` on any vector `p`. -/
theorem inv_phaseRetrieval_shifted_toEuclideanLin (a p : EuclideanSpace ℝ (Fin d)) {η s : ℝ}
    (hη : η ≠ 0) (hd : 1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0) :
    (s • phaseRetrievalMat a + η⁻¹ • 1)⁻¹.toEuclideanLin p =
      η • (p - ((2 * η * s * ⟪a, p⟫) / (1 + 2 * η * s * ‖a‖ ^ 2)) • a) := by
  rw [inv_phaseRetrieval_shifted a hη hd]
  ext i
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mulVec,
    dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ j : Fin d, a i * a j * p j) = (∑ j : Fin d, p j * a j) * a i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- Linear-time primal system solver `xₜ - ((2 * η * s * ⟪a, xₜ⟫) / (1 + 2 * η * s * ‖a‖ ^ 2)) • a`
for the phase retrieval oracle. -/
def phaseRetrievalSolveSystem (a xₜ : EuclideanSpace ℝ (Fin d)) (η s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  xₜ - ((2 * η * s * ⟪a, xₜ⟫) / (1 + 2 * η * s * ‖a‖ ^ 2)) • a

/-- Unapplied defining formula for `phaseRetrievalSolveSystem`. -/
theorem phaseRetrievalSolveSystem_def (a xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    phaseRetrievalSolveSystem a xₜ η =
      fun s ↦ xₜ - ((2 * η * s * ⟪a, xₜ⟫) / (1 + 2 * η * s * ‖a‖ ^ 2)) • a := by rfl

/-- Pointwise evaluation formula for `phaseRetrievalSolveSystem`. -/
@[simp] theorem phaseRetrievalSolveSystem_apply (a xₜ : EuclideanSpace ℝ (Fin d)) (η s : ℝ) :
    phaseRetrievalSolveSystem a xₜ η s =
      xₜ - ((2 * η * s * ⟪a, xₜ⟫) / (1 + 2 * η * s * ‖a‖ ^ 2)) • a := by rfl

/-- Inner product of `phaseRetrievalSolveSystem a xₜ η s` with `a` when
`1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0`. -/
theorem inner_phaseRetrievalSolveSystem_self (a xₜ : EuclideanSpace ℝ (Fin d)) {η s : ℝ}
    (hd : 1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0) :
    ⟪phaseRetrievalSolveSystem a xₜ η s, a⟫ = ⟪a, xₜ⟫ / (1 + 2 * η * s * ‖a‖ ^ 2) := by
  rw [phaseRetrievalSolveSystem_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm xₜ a]
  field_simp [hd]; ring

/-- Coincidence between the general matrix-inverse primal minimizer `quadPrimalSol` and the
linear-time Sherman–Morrison formula `phaseRetrievalSolveSystem`. -/
theorem quadPrimalSol_phaseRetrieval_eq_solveSystem (a xₜ : EuclideanSpace ℝ (Fin d)) {η s : ℝ}
    (hη : η ≠ 0) (hd : 1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0) :
    quadPrimalSol (phaseRetrievalMat a) 0 xₜ η s = phaseRetrievalSolveSystem a xₜ η s := by
  rw [quadPrimalSol_apply, smul_zero, sub_zero,
    inv_phaseRetrieval_shifted_toEuclideanLin a (η⁻¹ • xₜ) hη hd, smul_sub, smul_smul,
    mul_inv_cancel₀ hη, one_smul, real_inner_smul_right, smul_smul, phaseRetrievalSolveSystem_apply]
  congr 2; field_simp [hη, hd]

/-- Phase retrieval dual evaluation oracle
`-(1 / 2) * ⟪η⁻¹ • xₜ, phaseRetrievalSolveSystem a xₜ η s⟫ - s * y`. -/
def phaseRetrievalDualEval (a xₜ : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) : ℝ :=
  -(1 / 2) * ⟪η⁻¹ • xₜ, phaseRetrievalSolveSystem a xₜ η s⟫ - s * y

/-- Unapplied defining formula for `phaseRetrievalDualEval`. -/
theorem phaseRetrievalDualEval_def (a xₜ : EuclideanSpace ℝ (Fin d)) (y η : ℝ) :
    phaseRetrievalDualEval a xₜ y η =
      fun s ↦ -(1 / 2) * ⟪η⁻¹ • xₜ, phaseRetrievalSolveSystem a xₜ η s⟫ - s * y := by rfl

/-- Pointwise evaluation formula for `phaseRetrievalDualEval`. -/
@[simp] theorem phaseRetrievalDualEval_apply (a xₜ : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    phaseRetrievalDualEval a xₜ y η s =
      -(1 / 2) * ⟪η⁻¹ • xₜ, phaseRetrievalSolveSystem a xₜ η s⟫ - s * y := by rfl

private lemma phaseRetrievalDualEval_eq_rat (a xₜ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {η : ℝ} (hη : η ≠ 0) (s : ℝ) :
    phaseRetrievalDualEval a xₜ y η s =
      -(1 / (2 * η)) * ‖xₜ‖ ^ 2 + (s * ⟪a, xₜ⟫ ^ 2) / (1 + 2 * η * s * ‖a‖ ^ 2) - s * y := by
  rw [phaseRetrievalDualEval_apply, phaseRetrievalSolveSystem_apply, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm xₜ a]
  field_simp [hη]; ring

/-- On `Set.Icc (-1 : ℝ) 1`, `quadDualReal` for phase retrieval equals `phaseRetrievalDualEval`
plus the constant shift `(1 / (2 * η)) * ‖xₜ‖ ^ 2`. -/
theorem quadDualReal_phaseRetrieval_eq_dualEval (a xₜ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {η s : ℝ} (hη : η ≠ 0) (hd : 1 + 2 * η * s * ‖a‖ ^ 2 ≠ 0)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    quadDualReal (fun z ↦ (absLoss z : EReal)) (phaseRetrievalMat a) 0 xₜ (-y) η s =
      phaseRetrievalDualEval a xₜ y η s + (1 / (2 * η)) * ‖xₜ‖ ^ 2 := by
  have hsol := quadPrimalSol_phaseRetrieval_eq_solveSystem a xₜ hη hd
  rw [quadPrimalSol_apply, smul_zero, sub_zero] at hsol
  rw [quadDualReal_apply, smul_zero, sub_zero, hsol, fenchelConjugate_absLoss,
    TauCeti.erealIndicator_of_mem hs, EReal.toReal_zero, phaseRetrievalDualEval_apply]
  ring

/-- Phase retrieval dual derivative oracle `⟪phaseRetrievalSolveSystem a xₜ η s, a⟫ ^ 2 - y`. -/
def phaseRetrievalDualDeriv (a xₜ : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) : ℝ :=
  ⟪phaseRetrievalSolveSystem a xₜ η s, a⟫ ^ 2 - y

/-- Unapplied defining formula for `phaseRetrievalDualDeriv`. -/
theorem phaseRetrievalDualDeriv_def (a xₜ : EuclideanSpace ℝ (Fin d)) (y η : ℝ) :
    phaseRetrievalDualDeriv a xₜ y η =
      fun s ↦ ⟪phaseRetrievalSolveSystem a xₜ η s, a⟫ ^ 2 - y := by rfl

/-- Pointwise evaluation formula for `phaseRetrievalDualDeriv`. -/
@[simp] theorem phaseRetrievalDualDeriv_apply (a xₜ : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    phaseRetrievalDualDeriv a xₜ y η s = ⟪phaseRetrievalSolveSystem a xₜ η s, a⟫ ^ 2 - y := by
  rfl

/-- Exact derivative of `phaseRetrievalDualEval` at any `s₀` where `0 < η` and
`1 + 2 * η * s₀ * ‖a‖ ^ 2 ≠ 0`. -/
theorem hasDerivAt_phaseRetrievalDualEval (a xₜ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {η s₀ : ℝ} (hη : 0 < η) (hd : 1 + 2 * η * s₀ * ‖a‖ ^ 2 ≠ 0) :
    HasDerivAt (phaseRetrievalDualEval a xₜ y η)
      (phaseRetrievalDualDeriv a xₜ y η s₀) s₀ := by
  have hfun : phaseRetrievalDualEval a xₜ y η = fun s ↦
      -(1 / (2 * η)) * ‖xₜ‖ ^ 2 + (s * ⟪a, xₜ⟫ ^ 2) / (1 + 2 * η * s * ‖a‖ ^ 2) - s * y :=
    funext (phaseRetrievalDualEval_eq_rat a xₜ y hη.ne')
  rw [hfun, phaseRetrievalDualDeriv_apply, inner_phaseRetrievalSolveSystem_self a xₜ hd]
  have hnum : HasDerivAt (fun s : ℝ ↦ s * ⟪a, xₜ⟫ ^ 2) (1 * ⟪a, xₜ⟫ ^ 2) s₀ :=
    (hasDerivAt_id s₀).mul_const (⟪a, xₜ⟫ ^ 2)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + 2 * η * s * ‖a‖ ^ 2) (2 * η * ‖a‖ ^ 2) s₀ := by
    have h1 : (fun s : ℝ ↦ 1 + 2 * η * s * ‖a‖ ^ 2) =
        fun s : ℝ ↦ 1 + s * (2 * η * ‖a‖ ^ 2) := funext fun s ↦ by ring
    rw [h1]
    simpa using ((hasDerivAt_id s₀).mul_const (2 * η * ‖a‖ ^ 2)).const_add 1
  have hquot := hnum.div hden hd
  have hlin : HasDerivAt (fun s : ℝ ↦ s * y) y s₀ := by
    simpa using (hasDerivAt_id s₀).mul_const y
  refine (((hasDerivAt_const s₀ (-(1 / (2 * η)) * ‖xₜ‖ ^ 2)).add hquot).sub hlin).congr_deriv ?_
  field_simp [hd]; ring

/-- Exact derivative of `quadDualReal` for phase retrieval on the open conjugate domain
`Set.Ioo (-1 : ℝ) 1`. -/
theorem hasDerivAt_quadDualReal_phaseRetrieval (a xₜ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {η s₀ : ℝ} (hη : 0 < η) (hd : 1 + 2 * η * s₀ * ‖a‖ ^ 2 ≠ 0)
    (hs₀ : s₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (quadDualReal (fun z ↦ (absLoss z : EReal)) (phaseRetrievalMat a) 0 xₜ (-y) η)
      (phaseRetrievalDualDeriv a xₜ y η s₀) s₀ := by
  have hd_cont : Continuous (fun s : ℝ ↦ 1 + 2 * η * s * ‖a‖ ^ 2) := by fun_prop
  have hev : quadDualReal (fun z ↦ (absLoss z : EReal)) (phaseRetrievalMat a) 0 xₜ (-y) η =ᶠ[𝓝 s₀]
      fun s ↦ phaseRetrievalDualEval a xₜ y η s + (1 / (2 * η)) * ‖xₜ‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2, hd_cont.continuousAt.eventually_ne hd]
      with s hs hds
    exact quadDualReal_phaseRetrieval_eq_dualEval a xₜ y hη.ne' hds (Set.Ioo_subset_Icc_self hs)
  exact ((hasDerivAt_phaseRetrievalDualEval a xₜ y hη hd).add_const
    ((1 / (2 * η)) * ‖xₜ‖ ^ 2)).congr_of_eventuallyEq hev

end ShermanMorrisonOracles

/-! ### End-to-end dual attainment and unique primal proximal recovery -/

section ProximalRecovery

variable {d : ℕ}

/-- End-to-end proximal theorem for phase retrieval under `0 < η` and `2 * η * ‖a‖ ^ 2 < 1`:
`phaseRetrievalDualEval a xₜ y η` attains its maximum on `Set.Icc (-1 : ℝ) 1`, and for every
maximizer `sStar ∈ Set.Icc (-1 : ℝ) 1`, `phaseRetrievalSolveSystem a xₜ η sStar` is the unique
global minimizer of `x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2` and equals
`TauCeti.proximalMap (fun x ↦ (phaseRetrievalLoss a y x : EReal)) ⟨η, hη.le⟩ xₜ`. -/
theorem phaseRetrieval_dual_attainment_and_recovery (a xₜ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {η : ℝ} (hη : 0 < η) (hstep : 2 * η * ‖a‖ ^ 2 < 1) :
    (∃ sStar ∈ Set.Icc (-1 : ℝ) 1,
      IsMaxOn (phaseRetrievalDualEval a xₜ y η) (Set.Icc (-1) 1) sStar) ∧
    ∀ sStar ∈ Set.Icc (-1 : ℝ) 1,
      IsMaxOn (phaseRetrievalDualEval a xₜ y η) (Set.Icc (-1) 1) sStar →
        IsMinOn (fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ (phaseRetrievalSolveSystem a xₜ η sStar) ∧
        (∀ u, IsMinOn (fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ u → u = phaseRetrievalSolveSystem a xₜ η sStar) ∧
        TauCeti.proximalMap (fun x ↦ (phaseRetrievalLoss a y x : EReal)) ⟨η, hη.le⟩ xₜ =
          phaseRetrievalSolveSystem a xₜ η sStar ∧
        phaseRetrievalLoss a y (phaseRetrievalSolveSystem a xₜ η sStar) +
          (1 / (2 * η)) * ‖phaseRetrievalSolveSystem a xₜ η sStar - xₜ‖ ^ 2 =
            phaseRetrievalDualEval a xₜ y η sStar + (1 / (2 * η)) * ‖xₜ‖ ^ 2 := by
  let hE : ℝ → EReal := fun z ↦ (absLoss z : EReal)
  have hdom : {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤} = Set.Icc (-1 : ℝ) 1 := by
    ext s; rw [mem_ofPred_eq, fenchelConjugate_absLoss]
    by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hs]
  have hlip : ∀ w z : ℝ, |absLoss w - absLoss z| ≤ 1 * |w - z| := fun w z ↦ by
    simpa only [one_mul] using abs_absLoss_sub_le w z
  have hpos : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤ →
      (s • phaseRetrievalMat a + η⁻¹ • 1).PosDef := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := hdom ▸ hs
    exact (phaseRetrieval_posDef_and_strictConvexOn a xₜ y hη hstep hs_mem).2.1
  obtain ⟨⟨s₀, hs₀_dom, hs₀_max⟩, hrec⟩ :=
    quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal convexOn_absLoss hlip
      (A := phaseRetrievalMat a) 0 xₜ (-y) hη hpos
  have hdual_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      quadDualReal hE (phaseRetrievalMat a) 0 xₜ (-y) η s =
        phaseRetrievalDualEval a xₜ y η s + (1 / (2 * η)) * ‖xₜ‖ ^ 2 := fun s hs ↦
    quadDualReal_phaseRetrieval_eq_dualEval a xₜ y hη.ne'
      (phaseRetrieval_posDef_and_strictConvexOn a xₜ y hη hstep hs).1.ne' hs
  have hs₀_icc : s₀ ∈ Set.Icc (-1 : ℝ) 1 := hdom ▸ hs₀_dom
  have hs₀_max_eval : IsMaxOn (phaseRetrievalDualEval a xₜ y η) (Set.Icc (-1) 1) s₀ :=
    isMaxOn_iff.2 fun s hs ↦ by
      have hle := isMaxOn_iff.1 hs₀_max s (hdom.symm ▸ hs)
      rw [hdual_eq s hs, hdual_eq s₀ hs₀_icc] at hle; linarith
  refine ⟨⟨s₀, hs₀_icc, hs₀_max_eval⟩, fun sStar hsStar hsStar_max ↦ ?_⟩
  have hsStar_max_quad :
      IsMaxOn (quadDualReal hE (phaseRetrievalMat a) 0 xₜ (-y) η)
        {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤} sStar :=
    isMaxOn_iff.2 fun s hs ↦ by
      have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := hdom ▸ hs
      rw [hdual_eq s hs_icc, hdual_eq sStar hsStar]
      linarith [isMaxOn_iff.1 hsStar_max s hs_icc]
  obtain ⟨_, hmin_q, huniq_q, hval_q⟩ := hrec sStar (hdom.symm ▸ hsStar) hsStar_max_quad
  have hsol_eq : quadPrimalSol (phaseRetrievalMat a) 0 xₜ η sStar =
      phaseRetrievalSolveSystem a xₜ η sStar :=
    quadPrimalSol_phaseRetrieval_eq_solveSystem a xₜ hη.ne'
      (phaseRetrieval_posDef_and_strictConvexOn a xₜ y hη hstep hsStar).1.ne'
  have hobj_eq : (fun x ↦ absLoss (quadForm (phaseRetrievalMat a) 0 (-y) x) +
      (1 / (2 * η)) * ‖x - xₜ‖ ^ 2) =
      fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 :=
    funext fun x ↦ by rw [← phaseRetrievalLoss_eq_absLoss_quadForm]
  rw [hsol_eq, hobj_eq] at hmin_q
  have huniq : ∀ u, IsMinOn (fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
      Set.univ u → u = phaseRetrievalSolveSystem a xₜ η sStar := fun u hu ↦ by
    rw [← hsol_eq]; exact huniq_q u (hobj_eq.symm ▸ hu)
  let τ : ℝ≥0 := ⟨η, hη.le⟩
  have hτ : 0 < τ := hη
  let φ : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ (phaseRetrievalLoss a y x : EReal)
  have hres_iff (u : EuclideanSpace ℝ (Fin d)) :
      u ∈ TauCeti.moreauYosidaResolvent φ τ xₜ ↔
        IsMinOn (fun x ↦ phaseRetrievalLoss a y x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ u := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xₜ u,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xₜ z,
      dist_comm xₜ u, dist_comm xₜ z, dist_eq_norm, dist_eq_norm]
    dsimp only [φ]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hτ_coe : (τ : ℝ) = η := rfl
    rw [hτ_coe, div_eq_inv_mul, div_eq_inv_mul, ← one_div]
  have hprox_mem := TauCeti.proximalMap_mem_of_nonempty
    ⟨phaseRetrievalSolveSystem a xₜ η sStar, (hres_iff _).2 hmin_q⟩
  have hprox := huniq _ ((hres_iff _).1 hprox_mem)
  rw [hsol_eq, ← phaseRetrievalLoss_eq_absLoss_quadForm, hdual_eq sStar hsStar] at hval_q
  exact ⟨hmin_q, huniq, hprox, hval_q⟩

end ProximalRecovery

end Papers.arxiv_2205_01457

end
