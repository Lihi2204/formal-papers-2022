module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v2), https://arxiv.org/abs/2208.03001v2, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2208_03001.BlochPullback
public import Papers.arxiv_2208_03001.Defs
public import Papers.arxiv_2208_03001.RaySpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Multi-Level Molecular Hamiltonian and the Quantum Geometric Tensor (Section 6)

Formalization of Section 6 (`mainclean.tex`, lines 436–502, eqs. `molecular`–`geompot`) of
Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v2`):

1. Hellmann-Feynman formula (`hellmann_feynman_inner`) and completeness
   (`sum_ketBra_orthonormal_eq_one`).
2. `quantumGeometricTensor_eq_proj_inner` and `fubiniStudyHerm_eq_quantumGeometricTensor`:
   `𝒱ᵢⱼ = ⟨∂ᵢ eₙ | (I - |eₙ⟩⟨eₙ|) | ∂ⱼ eₙ⟩`.
3. `quantumGeometricTensor_conj_symm`, `quantumGeometricTensor_real_part_eq_fubiniStudy`,
   `quantumGeometricTensor_real_part_posSemidef_and_contraction`,
   `quantumGeometricTensor_mass_weighted_contraction_nonneg`, and
   `quantumGeometricTensor_imag_part_eq_berryCurvature`.
4. `sphereBloch_qgt_witness`: concrete smooth non-degenerate 2-level witness on `ℝ²` inhabiting
   all Section 6 hypotheses simultaneously with nonzero `𝒱ᵢⱼ` and Berry curvature.

## Main declarations

* `Papers.arxiv_2208_03001.matrixPartialDeriv_isHermitian`, `ketBra_toEuclideanLin_apply`,
  `sum_ketBra_orthonormal_eq_one`, `hellmann_feynman_inner`, `proj_inner_eq_fubiniStudyHerm`,
  `quantumGeometricTensor_eq_proj_inner`, `fubiniStudyHerm_eq_quantumGeometricTensor`.
* `Papers.arxiv_2208_03001.quantumGeometricTensor_conj_symm`,
  `quantumGeometricTensor_real_part_eq_fubiniStudy`,
  `quantumGeometricTensor_real_part_posSemidef_and_contraction`,
  `quantumGeometricTensor_mass_weighted_contraction_nonneg`,
  `quantumGeometricTensor_imag_part_eq_berryCurvature`.
* `Papers.arxiv_2208_03001.sphereBlochUnitVec`, `sphereBlochHam`, `sphereBlochEigenval`,
  `sphereBlochEigenstate`, `sphereBloch_qgt_witness`.

## Source correspondence

Corresponds to Section 6 (`mainclean.tex`, lines 436–502, eqs. `molecular`–`geompot`) of
`arXiv:2208.03001v2`.

## Formalization Notes

None in Section 6.
-/

public section

namespace Papers.arxiv_2208_03001

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Private Algebraic, Pauli, and Calculus Helpers -/

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma pauli_zero_zero (v : Fin 3 → ℝ) : TauCeti.pauli v 0 0 = (v 2 : ℂ) := by
  simp [TauCeti.pauli_apply]

private lemma pauli_zero_one (v : Fin 3 → ℝ) :
    TauCeti.pauli v 0 1 = (v 0 : ℂ) - (v 1 : ℂ) * I := by simp [TauCeti.pauli_apply]

private lemma pauli_one_zero (v : Fin 3 → ℝ) :
    TauCeti.pauli v 1 0 = (v 0 : ℂ) + (v 1 : ℂ) * I := by simp [TauCeti.pauli_apply]

private lemma pauli_one_one (v : Fin 3 → ℝ) : TauCeti.pauli v 1 1 = -(v 2 : ℂ) := by
  simp [TauCeti.pauli_apply]

private lemma isHermitian_inner_toEuclideanLin {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℂ (Fin N)) :
    ⟪A.toEuclideanLin u, v⟫_ℂ = ⟪u, A.toEuclideanLin v⟫_ℂ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hba : (starRingEnd ℂ) (A b a) = A a b := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA a) b
  rw [hba]; ring

private lemma differentiableAt_coord_complex {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (a : Fin m) : DifferentiableAt ℝ (fun x ↦ f x a) R :=
  ((EuclideanSpace.proj a : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars
    ℝ).differentiableAt.comp R hf

private lemma partialDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (c : F) (R : EuclideanSpace ℝ (Fin d)) : partialDeriv i (fun _ ↦ c) R = 0 := by
  rw [partialDeriv_def, (hasFDerivAt_const c R).fderiv, zero_apply]

private lemma partialDeriv_comp_clm {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : EuclideanSpace ℝ (Fin d) → E} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ L (f x)) R = L (partialDeriv i f R) := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (L ∘ f) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(L.hasFDerivAt.comp R hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

private lemma partialDeriv_coord_complex {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) (k : Fin m) :
    partialDeriv i (fun x ↦ f x k) R = partialDeriv i f R k := by
  simpa using partialDeriv_comp_clm
    ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars ℝ) hf i

private lemma partialDeriv_coord_real {d : ℕ} (i k : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) R = if k = i then 1 else 0 := by
  rw [partialDeriv_def]
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k)) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv]; simp [EuclideanSpace.basisFun_apply]

private lemma partialDeriv_comp_real {d : ℕ} {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} {g' : ℝ} (hg : HasDerivAt g g' (h R))
    (hh : DifferentiableAt ℝ h R) (i : Fin d) :
    partialDeriv i (fun x ↦ g (h x)) R = g' * partialDeriv i h R := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (g ∘ h) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(hg.comp_hasFDerivAt R hh.hasFDerivAt).fderiv]; simp [smul_eq_mul]

private lemma partialDeriv_comp_complex {d : ℕ} {g : ℂ → ℂ} {h : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} {g' : ℂ} (hg : HasDerivAt g g' (h R))
    (hh : DifferentiableAt ℝ h R) (i : Fin d) :
    partialDeriv i (fun x ↦ g (h x)) R = g' * partialDeriv i h R := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (g ∘ h) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(hg.comp_hasFDerivAt R hh.hasFDerivAt).fderiv]; simp [smul_eq_mul]

private lemma partialDeriv_star_complex {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ star (f x)) R = star (partialDeriv i f R) := by
  simpa using partialDeriv_comp_clm (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap hf i

private lemma partialDeriv_inner_left_const {d n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ ⟪v, f x⟫_ℂ) R = ⟪v, partialDeriv i f R⟫_ℂ := by
  simpa using partialDeriv_comp_clm ((innerSL ℂ v).restrictScalars ℝ) hf i

private lemma partialDeriv_mul_complex {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f R)
    (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ f x * g x) R =
      partialDeriv i f R * g R + f R * partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma partialDeriv_inner_eq {d n : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ ⟪f x, g x⟫_ℂ) R =
      ⟪partialDeriv i f R, g R⟫_ℂ + ⟪f R, partialDeriv i g R⟫_ℂ := by
  have hsum : (fun x ↦ ⟪f x, g x⟫_ℂ) = fun x ↦ ∑ a : Fin n, star (f x a) * g x a := by
    ext x; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hfa (a : Fin n) := differentiableAt_coord_complex hf a
  have hga (a : Fin n) := differentiableAt_coord_complex hg a
  have hf_der : HasFDerivAt (fun x ↦ ∑ a : Fin n, star (f x a) * g x a)
      (∑ a : Fin n, fderiv ℝ (fun x ↦ star (f x a) * g x a) R) R :=
    HasFDerivAt.fun_sum fun a _ ↦ ((hfa a).star.fun_mul (hga a)).hasFDerivAt
  rw [hsum, partialDeriv_def, hf_der.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← partialDeriv_def]
  have hterm (a : Fin n) : partialDeriv i (fun x ↦ star (f x a) * g x a) R =
      star (partialDeriv i f R a) * g R a + star (f R a) * partialDeriv i g R a := by
    rw [partialDeriv_mul_complex (hfa a).star (hga a) i, partialDeriv_star_complex (hfa a) i,
      partialDeriv_coord_complex hf i a, partialDeriv_coord_complex hg i a]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma partialDeriv_matrix_mulVec_inner {d N : ℕ} (w : EuclideanSpace ℂ (Fin N))
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)} {R : EuclideanSpace ℝ (Fin d)}
    (hH : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R) (hv : DifferentiableAt ℝ v R)
    (i : Fin d) :
    partialDeriv i (fun x ↦ ⟪w, (H x).toEuclideanLin (v x)⟫_ℂ) R =
      ⟪w, (matrixPartialDeriv i H R).toEuclideanLin (v R)⟫_ℂ +
        ⟪w, (H R).toEuclideanLin (partialDeriv i v R)⟫_ℂ := by
  have hsum : (fun x ↦ ⟪w, (H x).toEuclideanLin (v x)⟫_ℂ) =
      fun x ↦ ∑ a : Fin N, ∑ b : Fin N, star (w a) * (H x a b * v x b) := by
    ext x
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hvb (b : Fin N) := differentiableAt_coord_complex hv b
  have htot : HasFDerivAt (fun x ↦ ∑ a : Fin N, ∑ b : Fin N, star (w a) * (H x a b * v x b))
      (∑ a : Fin N, ∑ b : Fin N, fderiv ℝ (fun x ↦ star (w a) * (H x a b * v x b)) R) R :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
      ((differentiableAt_const (star (w a))).fun_mul ((hH a b).fun_mul (hvb b))).hasFDerivAt
  rw [hsum, partialDeriv_def, htot.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← partialDeriv_def]
  have hterm (a b : Fin N) : partialDeriv i (fun x ↦ star (w a) * (H x a b * v x b)) R =
      star (w a) * (matrixPartialDeriv i H R a b * v R b) +
        star (w a) * (H R a b * partialDeriv i v R b) := by
    rw [partialDeriv_mul_complex (differentiableAt_const _) ((hH a b).fun_mul (hvb b)) i,
      partialDeriv_const, zero_mul, zero_add, partialDeriv_mul_complex (hH a b) (hvb b) i,
      ← matrixPartialDeriv_apply, partialDeriv_coord_complex hv i b]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma partialDeriv_comm_of_contDiffAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    {R : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f R) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) R = partialDeriv j (partialDeriv i f) R := by
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hf with ⟨f', ⟨u, hu, hfu⟩, hf'⟩
  have hf'' : HasFDerivAt f' (fderiv ℝ f' R) R := (hf'.differentiableAt (by simp)).hasFDerivAt
  have hder (k : Fin d) : HasFDerivAt (partialDeriv k f)
      ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.basisFun (Fin d) ℝ k)).comp
        (fderiv ℝ f' R)) R :=
    HasFDerivAt.congr_of_eventuallyEq
      ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.basisFun (Fin d) ℝ k)).hasFDerivAt.comp
        R hf'') (Filter.eventually_of_mem hu fun x hx ↦ by
          rw [partialDeriv_def, (hfu x hx).fderiv]; rfl)
  have hsymm := second_derivative_symmetric_of_eventually_of_real
    (Filter.eventually_of_mem hu hfu) hf'' (EuclideanSpace.basisFun (Fin d) ℝ i)
    (EuclideanSpace.basisFun (Fin d) ℝ j)
  rw [partialDeriv_def, (hder j).fderiv, partialDeriv_def, (hder i).fderiv]; exact hsymm

/-! ### Multi-Level Molecular Hamiltonian and Quantum Geometric Tensor (§6) -/

section QuantumGeometricTensor

/-- Entrywise partial derivative of a locally Hermitian matrix family `H` is Hermitian. -/
theorem matrixPartialDeriv_isHermitian {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ} {R : EuclideanSpace ℝ (Fin d)}
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R) (i : Fin d) :
    (matrixPartialDeriv i H R).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, matrixPartialDeriv_apply, matrixPartialDeriv_apply]
  have heq : ∀ᶠ x in 𝓝 R, H x a b = star (H x b a) := by
    filter_upwards [hH_herm] with x hx; exact (congrFun (congrFun hx a) b).symm
  have h1 : partialDeriv i (fun x ↦ H x a b) R = partialDeriv i (fun x ↦ star (H x b a)) R := by
    rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq]
  rw [h1, partialDeriv_star_complex (hH_diff b a) i]

/-- Rank-one projector evaluation: `|w⟩⟨w| v = ⟨w | v⟩ w`. -/
theorem ketBra_toEuclideanLin_apply {n : ℕ} (w v : EuclideanSpace ℂ (Fin n)) :
    (ketBra w w).toEuclideanLin v = ⟪w, v⟫_ℂ • w := by
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ketBra_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Completeness relation for an orthonormal basis of `ℂ^N`:
`∑ m, |eₘ⟩⟨eₘ| = I`. -/
theorem sum_ketBra_orthonormal_eq_one {N : ℕ} {b : Fin N → EuclideanSpace ℂ (Fin N)}
    (hb : Orthonormal ℂ b) : ∑ m : Fin N, ketBra (b m) (b m) = 1 := by
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a m ↦ b m a
  have hU_left : Uᴴ * U = 1 := by
    ext m k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have h_in : ∑ a : Fin N, star (b m a) * b k a = ⟪b m, b k⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h_in]
    by_cases hmk : m = k
    · subst hmk; simp [hb.1 m]
    · simp [hmk, hb.2 hmk]
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
  ext a c
  have h := congrFun (congrFun hU_right a) c
  rw [Matrix.mul_apply] at h
  simpa [U, Matrix.conjTranspose_apply, Matrix.sum_apply, ketBra_apply] using h

private lemma differentiableAt_eigenvalue {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_diff : DifferentiableAt ℝ e R) (he_norm : ‖e R‖ = 1)
    (heig : ∀ᶠ x in 𝓝 R, H x *ᵥ (e x).ofLp = (lam x : ℂ) • (e x).ofLp) :
    DifferentiableAt ℝ lam R := by
  have h_in_1 : ⟪e R, e R⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
  have h_in_diff : DifferentiableAt ℝ (fun x ↦ ⟪e R, e x⟫_ℂ) R :=
    ((innerSL ℂ (e R)).restrictScalars ℝ).differentiableAt.comp R he_diff
  have h_num_diff : DifferentiableAt ℝ (fun x ↦ ⟪e R, (H x).toEuclideanLin (e x)⟫_ℂ) R := by
    have heq : (fun x ↦ ⟪e R, (H x).toEuclideanLin (e x)⟫_ℂ) =
        fun x ↦ ∑ a : Fin N, ∑ b : Fin N, star (e R a) * (H x a b * e x b) := by
      ext x
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    exact DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      (differentiableAt_const _).fun_mul
        ((hH_diff a b).fun_mul (differentiableAt_coord_complex he_diff b))
  have h_nz : ∀ᶠ x in 𝓝 R, ⟪e R, e x⟫_ℂ ≠ 0 :=
    h_in_diff.continuousAt.eventually_ne (by rw [h_in_1]; exact one_ne_zero)
  have hlam_eq : ∀ᶠ x in 𝓝 R,
      lam x = (⟪e R, (H x).toEuclideanLin (e x)⟫_ℂ / ⟪e R, e x⟫_ℂ).re := by
    filter_upwards [heig, h_nz] with x hx hxz
    have hmul : ⟪e R, (H x).toEuclideanLin (e x)⟫_ℂ = (lam x : ℂ) * ⟪e R, e x⟫_ℂ := by
      have hx' : (H x).toEuclideanLin (e x) = (lam x : ℂ) • e x := by ext a; exact congrFun hx a
      rw [hx', inner_smul_right]
    rw [hmul, mul_div_cancel_right₀ _ hxz, Complex.ofReal_re]
  have hinv_diff : DifferentiableAt ℝ (fun x ↦ (⟪e R, e x⟫_ℂ)⁻¹) R := by
    have hne : ⟪e R, e R⟫_ℂ ≠ 0 := by rw [h_in_1]; exact one_ne_zero
    exact (((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp R
      h_in_diff.hasFDerivAt).differentiableAt
  have hdiv_diff : DifferentiableAt ℝ
      (fun x ↦ ⟪e R, (H x).toEuclideanLin (e x)⟫_ℂ / ⟪e R, e x⟫_ℂ) R := by
    simp_rw [div_eq_mul_inv]
    exact h_num_diff.fun_mul hinv_diff
  exact (Complex.reCLM.differentiableAt.comp R hdiv_diff).congr_of_eventuallyEq hlam_eq

/-- **Hellmann-Feynman formula** (`mainclean.tex`, §6): for distinct non-degenerate eigenstates
`m ≠ n`, `⟨eₘ(R) | ∂ᵢ eₙ(R)⟩ = ⟨eₘ(R) | ∂ᵢ H(R) eₙ(R)⟩ / (λₙ(R) - λₘ(R))`. -/
theorem hellmann_feynman_inner {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} {m n : Fin N} (hmn : m ≠ n)
    (hH_herm : (H R).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_m : H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hlam_ne : lam m R ≠ lam n R) (i : Fin d) :
    ⟪e m R, partialDeriv i (e n) R⟫_ℂ =
      ⟪e m R, (matrixPartialDeriv i H R).toEuclideanLin (e n R)⟫_ℂ /
        ((lam n R - lam m R : ℝ) : ℂ) := by
  have hlam_c : DifferentiableAt ℝ (fun x ↦ (lam n x : ℂ)) R :=
    Complex.ofRealCLM.differentiableAt.comp R
      (differentiableAt_eigenvalue hH_diff he_diff (he_orth.1 n) heig_n)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ⟪e m R, e n x⟫_ℂ
  have hg_diff : DifferentiableAt ℝ g R :=
    ((innerSL ℂ (e m R)).restrictScalars ℝ).differentiableAt.comp R he_diff
  have heq_f : ∀ᶠ x in 𝓝 R, ⟪e m R, (H x).toEuclideanLin (e n x)⟫_ℂ = (lam n x : ℂ) * g x := by
    filter_upwards [heig_n] with x hx
    have hx' : (H x).toEuclideanLin (e n x) = (lam n x : ℂ) • e n x := by ext a; exact congrFun hx a
    rw [hx', inner_smul_right]
  have h_lhs : partialDeriv i (fun x ↦ ⟪e m R, (H x).toEuclideanLin (e n x)⟫_ℂ) R =
      partialDeriv i (fun x ↦ (lam n x : ℂ) * g x) R := by
    rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq_f]
  rw [partialDeriv_matrix_mulVec_inner (e m R) hH_diff he_diff i,
    partialDeriv_mul_complex hlam_c hg_diff i, show g R = 0 from he_orth.2 hmn, mul_zero,
    zero_add, partialDeriv_inner_left_const (e m R) he_diff i] at h_lhs
  have hHm : ⟪e m R, (H R).toEuclideanLin (partialDeriv i (e n) R)⟫_ℂ =
      (lam m R : ℂ) * ⟪e m R, partialDeriv i (e n) R⟫_ℂ := by
    have h1 : (H R).toEuclideanLin (e m R) = (lam m R : ℂ) • e m R := by
      ext a; exact congrFun heig_m a
    rw [← isHermitian_inner_toEuclideanLin hH_herm, h1, inner_smul_left,
      starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  rw [hHm] at h_lhs
  have hdiff_ne : ((lam n R - lam m R : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]; exact hlam_ne.symm
  have hmul_eq : ((lam n R - lam m R : ℝ) : ℂ) * ⟪e m R, partialDeriv i (e n) R⟫_ℂ =
      ⟪e m R, (matrixPartialDeriv i H R).toEuclideanLin (e n R)⟫_ℂ := by
    push_cast; linear_combination -h_lhs
  exact (eq_div_iff hdiff_ne).mpr (by rw [mul_comm]; exact hmul_eq)

/-- Identification of the Fubini-Study Hermitian form with the projected derivative inner
product: `⟨∂ᵢ eₙ | (I - |eₙ⟩⟨eₙ|) | ∂ⱼ eₙ⟩ = fubiniStudyHerm eₙ (∂ᵢ eₙ) (∂ⱼ eₙ)`. -/
theorem proj_inner_eq_fubiniStudyHerm {d N : ℕ}
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N))
    (R : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ⟪partialDeriv i e R, (1 - ketBra (e R) (e R)).toEuclideanLin (partialDeriv j e R)⟫_ℂ =
      fubiniStudyHerm (e R) (partialDeriv i e R) (partialDeriv j e R) := by
  rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_sub_right, ketBra_toEuclideanLin_apply, inner_smul_right,
    mul_comm ⟪e R, partialDeriv j e R⟫_ℂ, fubiniStudyHerm_def]

/-- Orthogonal-projector expression for the quantum geometric tensor (`mainclean.tex`, eq.
`vfield`):
`⟨∂ᵢ eₙ(R) | (I - |eₙ(R)⟩⟨eₙ(R)|) | ∂ⱼ eₙ(R)⟩ = quantumGeometricTensor e H lam n i j R`. -/
theorem quantumGeometricTensor_eq_proj_inner {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_all : ∀ m, H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    ⟪partialDeriv i (e n) R,
        (1 - ketBra (e n R) (e n R)).toEuclideanLin (partialDeriv j (e n) R)⟫_ℂ =
      quantumGeometricTensor e H lam n i j R := by
  have hcomp : 1 - ketBra (e n R) (e n R) =
      ∑ m ∈ Finset.univ.erase n, ketBra (e m R) (e m R) := by
    have h1 := sum_ketBra_orthonormal_eq_one he_orth
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)] at h1
    exact sub_eq_of_eq_add' h1.symm
  rw [hcomp, map_sum, LinearMap.sum_apply, inner_sum, quantumGeometricTensor_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
  rw [ketBra_toEuclideanLin_apply, inner_smul_right,
    ← inner_conj_symm (partialDeriv i (e n) R) (e m R),
    hellmann_feynman_inner hmn hH_herm.self_of_nhds hH_diff he_orth he_diff heig_n (heig_all m)
      (hnondeg m hmn) i,
    hellmann_feynman_inner hmn hH_herm.self_of_nhds hH_diff he_orth he_diff heig_n (heig_all m)
      (hnondeg m hmn) j]
  have hstar_num : star ⟪e m R, (matrixPartialDeriv i H R).toEuclideanLin (e n R)⟫_ℂ =
      ⟪e n R, (matrixPartialDeriv i H R).toEuclideanLin (e m R)⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm,
      isHermitian_inner_toEuclideanLin (matrixPartialDeriv_isHermitian hH_herm hH_diff i)]
  rw [map_div₀, ← Complex.star_def, hstar_num, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Equality between `fubiniStudyHerm` of state derivatives and `quantumGeometricTensor`. -/
theorem fubiniStudyHerm_eq_quantumGeometricTensor {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_all : ∀ m, H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    fubiniStudyHerm (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      quantumGeometricTensor e H lam n i j R := by
  rw [← proj_inner_eq_fubiniStudyHerm (e n) R i j]
  exact quantumGeometricTensor_eq_proj_inner n hH_herm hH_diff he_orth he_diff heig_n heig_all
    hnondeg i j

/-- Conjugate symmetry of the quantum geometric tensor (`mainclean.tex`, line 475):
`star (𝒱ⱼᵢ(R)) = 𝒱ᵢⱼ(R)`. -/
theorem quantumGeometricTensor_conj_symm {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    (e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N))
    (lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R) (i j : Fin d) :
    star (quantumGeometricTensor e H lam n j i R) = quantumGeometricTensor e H lam n i j R := by
  have hiH := matrixPartialDeriv_isHermitian hH_herm hH_diff i
  have hjH := matrixPartialDeriv_isHermitian hH_herm hH_diff j
  rw [quantumGeometricTensor_def, quantumGeometricTensor_def, star_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_div₀, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
  have h1 : star ⟪e n R, (matrixPartialDeriv j H R).toEuclideanLin (e m R)⟫_ℂ =
      ⟪e m R, (matrixPartialDeriv j H R).toEuclideanLin (e n R)⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, isHermitian_inner_toEuclideanLin hjH]
  have h2 : star ⟪e m R, (matrixPartialDeriv i H R).toEuclideanLin (e n R)⟫_ℂ =
      ⟪e n R, (matrixPartialDeriv i H R).toEuclideanLin (e m R)⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, isHermitian_inner_toEuclideanLin hiH]
  rw [← Complex.star_def, h1, h2, mul_comm]

/-- Real part of the quantum geometric tensor equals the Fubini-Study pullback metric
(`mainclean.tex`, eq. `fubinistudypullback`):
`fubiniStudyMetric (eₙ(R)) (∂ᵢ eₙ(R)) (∂ⱼ eₙ(R)) = ((𝒱ᵢⱼ + 𝒱ⱼᵢ) / 2).re`
and equals `(𝒱ᵢⱼ).re`. -/
theorem quantumGeometricTensor_real_part_eq_fubiniStudy {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_all : ∀ m, H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    fubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      ((quantumGeometricTensor e H lam n i j R +
        quantumGeometricTensor e H lam n j i R) / 2).re ∧
    fubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      (quantumGeometricTensor e H lam n i j R).re := by
  have h1 := fubiniStudyHerm_eq_quantumGeometricTensor n hH_herm hH_diff he_orth he_diff heig_n
    heig_all hnondeg i j
  have hre_sym : (quantumGeometricTensor e H lam n j i R).re =
      (quantumGeometricTensor e H lam n i j R).re := by
    simpa [Complex.star_def] using
      congrArg Complex.re (quantumGeometricTensor_conj_symm e lam n hH_herm hH_diff i j)
  have hre : fubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      (quantumGeometricTensor e H lam n i j R).re := by rw [fubiniStudyMetric_def, h1]
  refine ⟨?_, hre⟩
  rw [hre]; simp only [Complex.div_ofNat_re, Complex.add_re, hre_sym]; ring

/-- Positive semidefiniteness of the Fubini-Study pullback metric `γᵢⱼ = Re 𝒱ᵢⱼ` and
nonnegativity of `V_geom = g^{ij} γ_{ij}` (`mainclean.tex`, eq. `geompot` & lines 612–613). -/
theorem quantumGeometricTensor_real_part_posSemidef_and_contraction {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_all : ∀ m, H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) :
    (Matrix.of fun i j ↦ (quantumGeometricTensor e H lam n i j R).re).PosSemidef ∧
    (∀ {gInv : Matrix (Fin d) (Fin d) ℝ}, gInv.PosSemidef →
      0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        gInv i j * ((quantumGeometricTensor e H lam n i j R +
          quantumGeometricTensor e H lam n j i R) / 2).re) ∧
    (∀ {coeff : ℝ}, 0 ≤ coeff →
      coeff * ∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) i j * (quantumGeometricTensor e H lam n i j R).re =
        geomScalarPotential coeff (e n) R ∧ 0 ≤ geomScalarPotential coeff (e n) R) := by
  have hreal (i j : Fin d) := quantumGeometricTensor_real_part_eq_fubiniStudy n hH_herm hH_diff
    he_orth he_diff heig_n heig_all hnondeg i j
  have heq : (Matrix.of fun i j ↦ (quantumGeometricTensor e H lam n i j R).re) =
      Matrix.of fun i j ↦
        fubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) := by
    ext i j; exact (hreal i j).2.symm
  have hpsd : (Matrix.of fun i j ↦ (quantumGeometricTensor e H lam n i j R).re).PosSemidef := by
    rw [heq]; exact fubiniStudyMetric_posSemidef (he_orth.1 n) fun i ↦ partialDeriv i (e n) R
  refine ⟨hpsd, ?_, ?_⟩
  · intro gInv hg
    refine (contraction_posSemidef_nonneg hg hpsd).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.of_apply]; rw [← (hreal i j).2, (hreal i j).1]
  · intro coeff hcoeff
    have hgeom : coeff * ∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) i j * (quantumGeometricTensor e H lam n i j R).re =
        geomScalarPotential coeff (e n) R := by
      rw [geomScalarPotential_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [← (hreal i i).2, fubiniStudyMetric_self_eq]
    exact ⟨hgeom,
      hgeom ▸ mul_nonneg hcoeff (contraction_posSemidef_nonneg Matrix.PosSemidef.one hpsd)⟩

/-- Mass-weighted nuclear inverse metric contraction (`mainclean.tex`, §6 lines 498–501 and
§8 lines 610–614): for positive nuclear weights `M : Fin d → ℝ` (`0 < M i`) and kinetic prefactor
`ħ² / (2 M i)`, the contracted geometric potential
`∑ i, (hbar ^ 2 / (2 * M i)) * (Re 𝒱ᵢᵢ)` is nonnegative. -/
theorem quantumGeometricTensor_mass_weighted_contraction_nonneg {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_all : ∀ m, H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R)
    (hbar : ℝ) {mass : Fin d → ℝ} (hmass : ∀ i, 0 < mass i) :
    0 ≤ ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
        (quantumGeometricTensor e H lam n i i R).re ∧
      ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
          (quantumGeometricTensor e H lam n i i R).re =
        ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
          (‖partialDeriv i (e n) R‖ ^ 2 - ‖⟪e n R, partialDeriv i (e n) R⟫_ℂ‖ ^ 2) := by
  have hreal (i : Fin d) := quantumGeometricTensor_real_part_eq_fubiniStudy n hH_herm hH_diff
    he_orth he_diff heig_n heig_all hnondeg i i
  have hsum : ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
        (quantumGeometricTensor e H lam n i i R).re =
      ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
        (‖partialDeriv i (e n) R‖ ^ 2 - ‖⟪e n R, partialDeriv i (e n) R⟫_ℂ‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hreal i).2, fubiniStudyMetric_self_eq]
  refine ⟨?_, hsum⟩
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (sq_nonneg hbar)
    (mul_nonneg two_pos.le (hmass i).le)) ?_
  rw [← (hreal i).2]
  exact fubiniStudyMetric_self_nonneg (he_orth.1 n)

/-- Imaginary part of the quantum geometric tensor (`mainclean.tex`, eq. `magfield`):
`((𝒱ᵢⱼ - 𝒱ⱼᵢ) / (2 * I)).re = (𝒱ᵢⱼ).im`, and when `eₙ` is `C²` and normalized near `R`,
`berryCurvatureFromConn (berryConnection eₙ) i j R = 𝒱ᵢⱼ - 𝒱ⱼᵢ`. -/
theorem quantumGeometricTensor_imag_part_eq_berryCurvature {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    {e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (n : Fin N)
    (hH_herm : ∀ᶠ x in 𝓝 R, (H x).IsHermitian)
    (hH_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_norm : ∀ᶠ x in 𝓝 R, ‖e n x‖ = 1)
    (he_c2 : ContDiffAt ℝ 2 (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R, H x *ᵥ (e n x).ofLp = (lam n x : ℂ) • (e n x).ofLp)
    (heig_all : ∀ m, H R *ᵥ (e m R).ofLp = (lam m R : ℂ) • (e m R).ofLp)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    ((quantumGeometricTensor e H lam n i j R -
        quantumGeometricTensor e H lam n j i R) / (2 * I)).re =
      (quantumGeometricTensor e H lam n i j R).im ∧
    berryCurvatureFromConn (berryConnection (e n)) i j R =
      quantumGeometricTensor e H lam n i j R - quantumGeometricTensor e H lam n j i R := by
  have he_diff : DifferentiableAt ℝ (e n) R := he_c2.differentiableAt (by simp)
  have hconj := quantumGeometricTensor_conj_symm e lam n hH_herm hH_diff j i
  have hre_sym : (quantumGeometricTensor e H lam n j i R).re =
      (quantumGeometricTensor e H lam n i j R).re := by
    simpa [Complex.star_def] using (congrArg Complex.re hconj).symm
  have him_sym : (quantumGeometricTensor e H lam n j i R).im =
      -(quantumGeometricTensor e H lam n i j R).im := by
    simpa [Complex.star_def] using (congrArg Complex.im hconj).symm
  have him_eq : ((quantumGeometricTensor e H lam n i j R -
      quantumGeometricTensor e H lam n j i R) / (2 * I)).re =
      (quantumGeometricTensor e H lam n i j R).im := by
    have hsub : quantumGeometricTensor e H lam n i j R -
        quantumGeometricTensor e H lam n j i R =
        (2 * I) * ((quantumGeometricTensor e H lam n i j R).im : ℂ) := by
      apply Complex.ext
      · simp [hre_sym]
      · simp [him_sym]; ring
    rw [hsub, mul_div_cancel_left₀ _ (by simp [I_ne_zero]), Complex.ofReal_re]
  refine ⟨him_eq, ?_⟩
  have hcurv := berryCurvatureFromConn_eq_fubiniStudyHerm_sub he_norm he_c2 i j
  have hv (a b : Fin d) := fubiniStudyHerm_eq_quantumGeometricTensor n hH_herm hH_diff he_orth
    he_diff heig_n heig_all hnondeg a b
  rw [hcurv, hv i j, hv j i]

/-! #### Concrete Non-Trivial 2-Level Witness Inhabiting All §6 Hypotheses Jointly -/

/-- Unit Bloch direction `n̂(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` for `R = (θ, φ) ∈ ℝ²`. -/
noncomputable def sphereBlochUnitVec (R : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin (R 0) * Real.cos (R 1), Real.sin (R 0) * Real.sin (R 1), Real.cos (R 0)]

/-- Smooth 2-level Hamiltonian `H(θ, φ) = n̂(θ, φ) · σ` on `ℝ²`. -/
noncomputable def sphereBlochHam (R : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (sphereBlochUnitVec R)

/-- Non-degenerate eigenenergies `λ₀ = 1`, `λ₁ = -1` of `sphereBlochHam`. -/
noncomputable def sphereBlochEigenval (m : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if m = 0 then 1 else -1

/-- Global smooth orthonormal eigenbasis `{e₀(θ, φ), e₁(θ, φ)}` of `sphereBlochHam`. -/
noncomputable def sphereBlochEigenstate (m : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  if m = 0 then
    !₂[(Real.cos (R 0 / 2) : ℂ), Complex.exp (I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ)]
  else
    !₂[-(Real.sin (R 0 / 2) : ℂ), Complex.exp (I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ)]

/-- Definitional expansions and evaluations for the 2-level spherical witness. -/
theorem sphereBlochUnitVec_def (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochUnitVec R = !₂[Real.sin (R 0) * Real.cos (R 1),
      Real.sin (R 0) * Real.sin (R 1), Real.cos (R 0)] := by rfl

@[simp] theorem sphereBlochUnitVec_apply_zero (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochUnitVec R 0 = Real.sin (R 0) * Real.cos (R 1) := by rfl

@[simp] theorem sphereBlochUnitVec_apply_one (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochUnitVec R 1 = Real.sin (R 0) * Real.sin (R 1) := by rfl

@[simp] theorem sphereBlochUnitVec_apply_two (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochUnitVec R 2 = Real.cos (R 0) := by rfl

theorem sphereBlochHam_def (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochHam R = TauCeti.pauli (sphereBlochUnitVec R) := by rfl

theorem sphereBlochEigenval_def (m : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochEigenval m R = if m = 0 then 1 else -1 := by rfl

theorem sphereBlochEigenstate_def (m : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochEigenstate m R =
      if m = 0 then
        !₂[(Real.cos (R 0 / 2) : ℂ), Complex.exp (I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ)]
      else !₂[-(Real.sin (R 0 / 2) : ℂ),
        Complex.exp (I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ)] := by rfl

@[simp] theorem sphereBlochEigenval_zero (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochEigenval 0 R = 1 := by rfl

@[simp] theorem sphereBlochEigenval_one (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochEigenval 1 R = -1 := by rfl

@[simp] theorem sphereBlochEigenstate_zero (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochEigenstate 0 R =
      !₂[(Real.cos (R 0 / 2) : ℂ), Complex.exp (I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ)] := by
  rfl

@[simp] theorem sphereBlochEigenstate_one (R : EuclideanSpace ℝ (Fin 2)) :
    sphereBlochEigenstate 1 R = !₂[-(Real.sin (R 0 / 2) : ℂ),
      Complex.exp (I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ)] := by rfl

/-- Concrete non-trivial §6 witness (`sphereBlochHam`, `sphereBlochEigenstate`,
`sphereBlochEigenval`): satisfies all §6 hypotheses globally for all `R ∈ ℝ²`, and at
`R₀ = (π / 2, 0)` has nonzero geometric tensor `𝒱₀₀ = 𝒱₁₁ = 1/4`, `𝒱₀₁ = i/4`, and nonzero
Berry curvature `F₀₁ = i/2`. -/
theorem sphereBloch_qgt_witness :
    let R₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 2, 0]
    (∀ R, (sphereBlochHam R).IsHermitian) ∧
    (∀ R a b, ContDiffAt ℝ 2 (fun x ↦ sphereBlochHam x a b) R) ∧
    (∀ R, Orthonormal ℂ (fun m ↦ sphereBlochEigenstate m R)) ∧
    (∀ m R, ContDiffAt ℝ 2 (sphereBlochEigenstate m) R) ∧
    (∀ m R, sphereBlochHam R *ᵥ (sphereBlochEigenstate m R).ofLp =
      (sphereBlochEigenval m R : ℂ) • (sphereBlochEigenstate m R).ofLp) ∧
    (∀ m n R, m ≠ n → sphereBlochEigenval m R ≠ sphereBlochEigenval n R) ∧
    quantumGeometricTensor sphereBlochEigenstate sphereBlochHam sphereBlochEigenval 0 0 0 R₀ =
      1 / 4 ∧
    quantumGeometricTensor sphereBlochEigenstate sphereBlochHam sphereBlochEigenval 0 1 1 R₀ =
      1 / 4 ∧
    quantumGeometricTensor sphereBlochEigenstate sphereBlochHam sphereBlochEigenval 0 0 1 R₀ =
      I / 4 ∧
    (quantumGeometricTensor sphereBlochEigenstate sphereBlochHam sphereBlochEigenval 0 0 1
      R₀).im = 1 / 4 ∧
    berryCurvatureFromConn (berryConnection (sphereBlochEigenstate 0)) 0 1 R₀ = I / 2 ∧
    geomScalarPotential 1 (sphereBlochEigenstate 0) R₀ = 1 / 2 := by
  intro R₀
  have h_herm (R : EuclideanSpace ℝ (Fin 2)) : (sphereBlochHam R).IsHermitian := by
    rw [sphereBlochHam_def]; exact TauCeti.isHermitian_pauli _
  have hcd_R0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hcd_R1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h_H_cd (R : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
      ContDiffAt ℝ 2 (fun x ↦ sphereBlochHam x a b) R := by
    have h0 := hcd_R0.sin.mul hcd_R1.cos
    have h1 := hcd_R0.sin.mul hcd_R1.sin
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      simp only [sphereBlochHam_def, pauli_zero_zero, pauli_zero_one, pauli_one_zero,
        pauli_one_one, sphereBlochUnitVec_apply_zero, sphereBlochUnitVec_apply_one,
        sphereBlochUnitVec_apply_two]
    · exact (Complex.ofRealCLM.contDiff.comp hcd_R0.cos).contDiffAt
    · exact ((Complex.ofRealCLM.contDiff.comp h0).sub
        ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)).contDiffAt
    · exact ((Complex.ofRealCLM.contDiff.comp h0).add
        ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)).contDiffAt
    · exact (Complex.ofRealCLM.contDiff.comp hcd_R0.cos).neg.contDiffAt
  have hexp_norm (R : EuclideanSpace ℝ (Fin 2)) : ‖Complex.exp (I * (R 1 : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (R 1)
  have h_orth (R : EuclideanSpace ℝ (Fin 2)) :
      Orthonormal ℂ (fun m ↦ sphereBlochEigenstate m R) := by
    have hst : (starRingEnd ℂ) (Complex.exp (I * (R 1 : ℂ))) *
        Complex.exp (I * (R 1 : ℂ)) = 1 := by
      rw [← Complex.star_def, star_mul_self_complex, hexp_norm]; norm_num
    have hc2s2 : (Real.cos (R 0 / 2) : ℂ) ^ 2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (R 0 / 2)
    rw [orthonormal_iff_ite]; intro m k
    fin_cases m <;> fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, sphereBlochEigenstate_zero,
        sphereBlochEigenstate_one, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal]
    · linear_combination hc2s2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 * hst
    · linear_combination (Real.sin (R 0 / 2) : ℂ) * (Real.cos (R 0 / 2) : ℂ) * hst
    · linear_combination (Real.cos (R 0 / 2) : ℂ) * (Real.sin (R 0 / 2) : ℂ) * hst
    · linear_combination hc2s2 + (Real.cos (R 0 / 2) : ℂ) ^ 2 * hst
  have h_e_cd (m : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) :
      ContDiffAt ℝ 2 (sphereBlochEigenstate m) R := by
    have hcos_c : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (x 0 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hcd_R0.div_const 2).cos
    have hsin_c : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sin (x 0 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hcd_R0.div_const 2).sin
    have hexp_c := ((contDiff_const (c := I)).mul (Complex.ofRealCLM.contDiff.comp hcd_R1)).cexp
    have hcomp : ContDiffAt ℝ 2 (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm
        (fun a : Fin 2 ↦ sphereBlochEigenstate m R a) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.contDiff.contDiffAt
    have hpi : ∀ a : Fin 2, ContDiffAt ℝ 2 (fun x ↦ sphereBlochEigenstate m x a) R := by
      fin_cases m <;> intro a <;> fin_cases a <;> dsimp only
      · simpa [sphereBlochEigenstate_zero] using hcos_c.contDiffAt
      · simpa [sphereBlochEigenstate_zero] using (hexp_c.mul hsin_c).contDiffAt
      · simpa [sphereBlochEigenstate_one] using hsin_c.neg.contDiffAt
      · simpa [sphereBlochEigenstate_one] using (hexp_c.mul hcos_c).contDiffAt
    exact (hcomp.comp R (contDiffAt_pi.mpr hpi)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ext a; rfl)
  have h_eig (m : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) :
      sphereBlochHam R *ᵥ (sphereBlochEigenstate m R).ofLp =
        (sphereBlochEigenval m R : ℂ) • (sphereBlochEigenstate m R).ofLp := by
    have hsub_cos : (Real.cos (R 0) : ℂ) * (Real.cos (R 0 / 2) : ℂ) +
        (Real.sin (R 0) : ℂ) * (Real.sin (R 0 / 2) : ℂ) = (Real.cos (R 0 / 2) : ℂ) := by
      have h := (Real.cos_sub (R 0) (R 0 / 2)).symm
      rw [show R 0 - R 0 / 2 = R 0 / 2 by ring] at h; exact_mod_cast h
    have hsub_sin : (Real.sin (R 0) : ℂ) * (Real.cos (R 0 / 2) : ℂ) -
        (Real.cos (R 0) : ℂ) * (Real.sin (R 0 / 2) : ℂ) = (Real.sin (R 0 / 2) : ℂ) := by
      have h := (Real.sin_sub (R 0) (R 0 / 2)).symm
      rw [show R 0 - R 0 / 2 = R 0 / 2 by ring] at h; exact_mod_cast h
    have hexp_inv : Complex.exp (-(I * (R 1 : ℂ))) * Complex.exp (I * (R 1 : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h_nxp : ((Real.sin (R 0) * Real.cos (R 1) : ℝ) : ℂ) +
        ((Real.sin (R 0) * Real.sin (R 1) : ℝ) : ℂ) * I =
        (Real.sin (R 0) : ℂ) * Complex.exp (I * (R 1 : ℂ)) := by
      rw [mul_comm I (R 1 : ℂ), Complex.exp_ofReal_mul_I]; push_cast; ring
    have h_nxm : ((Real.sin (R 0) * Real.cos (R 1) : ℝ) : ℂ) -
        ((Real.sin (R 0) * Real.sin (R 1) : ℝ) : ℂ) * I =
        (Real.sin (R 0) : ℂ) * Complex.exp (-(I * (R 1 : ℂ))) := by
      rw [show -(I * (R 1 : ℂ)) = ((-R 1 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      push_cast [Real.cos_neg, Real.sin_neg]; ring
    ext a
    fin_cases m <;> fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      simp only [sphereBlochHam_def, pauli_zero_zero, pauli_zero_one, pauli_one_zero,
        pauli_one_one, sphereBlochUnitVec_apply_zero, sphereBlochUnitVec_apply_one,
        sphereBlochUnitVec_apply_two, sphereBlochEigenstate_zero, sphereBlochEigenstate_one,
        sphereBlochEigenval_zero, sphereBlochEigenval_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_one, Complex.ofReal_neg]
    · rw [h_nxm]
      linear_combination hsub_cos + (Real.sin (R 0) : ℂ) * (Real.sin (R 0 / 2) : ℂ) * hexp_inv
    · rw [h_nxp]; linear_combination Complex.exp (I * (R 1 : ℂ)) * hsub_sin
    · rw [h_nxm]
      linear_combination hsub_sin + (Real.sin (R 0) : ℂ) * (Real.cos (R 0 / 2) : ℂ) * hexp_inv
    · rw [h_nxp]; linear_combination -Complex.exp (I * (R 1 : ℂ)) * hsub_cos
  have h_nondeg (m n : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) (hmn : m ≠ n) :
      sphereBlochEigenval m R ≠ sphereBlochEigenval n R := by
    fin_cases m <;> fin_cases n <;> simp_all <;> norm_num
  have h_pd_e0 (k : Fin 2) : partialDeriv k (sphereBlochEigenstate 0) R₀ =
      if k = 0 then !₂[-(Real.sin (Real.pi / 4) : ℂ) / 2, (Real.cos (Real.pi / 4) : ℂ) / 2]
      else !₂[0, I * (Real.sin (Real.pi / 4) : ℂ)] := by
    have hR0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / 2) R₀ := by
      simp_rw [div_eq_mul_inv]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.fun_mul
        (differentiableAt_const (2 : ℝ)⁻¹)
    have hR1_r : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) R₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hR1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ)) R₀ :=
      Complex.ofRealCLM.differentiableAt.comp R₀ hR1_r
    have hcos_d : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0 / 2)) R₀ :=
      hR0.cos
    have hsin_d : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 0 / 2)) R₀ :=
      hR0.sin
    have hsin_c_d : DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.ofRealCLM (Real.sin (x 0 / 2))) R₀ :=
      Complex.ofRealCLM.differentiableAt.comp R₀ hsin_d
    have hexp_d : DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (I * (x 1 : ℂ))) R₀ :=
      ((Complex.hasDerivAt_exp (I * (R₀ 1 : ℂ))).comp_hasFDerivAt R₀
        ((differentiableAt_const I).fun_mul hR1).hasFDerivAt).differentiableAt
    have hval0 : R₀ 0 / 2 = Real.pi / 4 := by simp [R₀]; ring
    have hval1 : R₀ 1 = 0 := by simp [R₀]
    have hpd_r0 : partialDeriv k (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / 2) R₀ =
        if (0 : Fin 2) = k then 1 / 2 else 0 := by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        (1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / 2) = fun x ↦ L x := by
        ext x; simp [L, div_eq_inv_mul, mul_comm]
      rw [heq, partialDeriv_def, L.hasFDerivAt.fderiv]
      simp only [L, FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.basisFun_apply, smul_eq_mul]
      fin_cases k <;> simp
    ext a; rw [← partialDeriv_coord_complex ((h_e_cd 0 R₀).differentiableAt (by simp)) k a]
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have hf0 : (fun x ↦ sphereBlochEigenstate 0 x 0) =
          fun x ↦ Complex.ofRealCLM (Real.cos (x 0 / 2)) := by
        ext x; simp [sphereBlochEigenstate_zero]
      rw [hf0, partialDeriv_comp_clm Complex.ofRealCLM hcos_d k,
        partialDeriv_comp_real (Real.hasDerivAt_cos (R₀ 0 / 2)) hR0 k, hval0, hpd_r0]
      fin_cases k <;> simp [div_eq_inv_mul, mul_comm]
    · have hf1 : (fun x ↦ sphereBlochEigenstate 0 x 1) =
          fun x ↦ Complex.exp (I * (x 1 : ℂ)) * Complex.ofRealCLM (Real.sin (x 0 / 2)) := by
        ext x; simp [sphereBlochEigenstate_zero]
      rw [hf1, partialDeriv_mul_complex hexp_d hsin_c_d k,
        partialDeriv_comp_complex (Complex.hasDerivAt_exp (I * (R₀ 1 : ℂ)))
          ((differentiableAt_const I).fun_mul hR1) k,
        partialDeriv_mul_complex (differentiableAt_const I) hR1 k,
        partialDeriv_const, zero_mul, zero_add,
        show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ)) = fun x ↦ Complex.ofRealCLM (x 1)
          from rfl,
        partialDeriv_comp_clm Complex.ofRealCLM hR1_r k,
        partialDeriv_coord_real, partialDeriv_comp_clm Complex.ofRealCLM hsin_d k,
        partialDeriv_comp_real (Real.hasDerivAt_sin (R₀ 0 / 2)) hR0 k, hval0, hval1, hpd_r0]
      fin_cases k <;> simp [div_eq_inv_mul, mul_comm]
  have he0_at_R0 : sphereBlochEigenstate 0 R₀ =
      !₂[(Real.cos (Real.pi / 4) : ℂ), (Real.sin (Real.pi / 4) : ℂ)] := by
    have h0 : R₀ 0 / 2 = Real.pi / 4 := by simp [R₀]; ring
    have h1 : R₀ 1 = 0 := by simp [R₀]
    ext a; fin_cases a <;> simp [sphereBlochEigenstate_zero, h0, h1]
  have hH_h : ∀ᶠ x in 𝓝 R₀, (sphereBlochHam x).IsHermitian := Filter.Eventually.of_forall h_herm
  have hH_d (a b) := (h_H_cd R₀ a b).differentiableAt (by simp)
  have he0_d := (h_e_cd 0 R₀).differentiableAt (by simp)
  have heig0 : ∀ᶠ x in 𝓝 R₀, sphereBlochHam x *ᵥ (sphereBlochEigenstate 0 x).ofLp =
      (sphereBlochEigenval 0 x : ℂ) • (sphereBlochEigenstate 0 x).ofLp :=
    Filter.Eventually.of_forall (h_eig 0)
  have heig_all m := h_eig m R₀
  have hnd m (hm : m ≠ 0) := h_nondeg m 0 R₀ hm
  have hqgt (i j : Fin 2) :
      quantumGeometricTensor sphereBlochEigenstate sphereBlochHam sphereBlochEigenval 0 i j R₀ =
        fubiniStudyHerm (sphereBlochEigenstate 0 R₀)
          (partialDeriv i (sphereBlochEigenstate 0) R₀)
          (partialDeriv j (sphereBlochEigenstate 0) R₀) :=
    (fubiniStudyHerm_eq_quantumGeometricTensor 0 hH_h hH_d (h_orth R₀) he0_d heig0 heig_all hnd
      i j).symm
  have hc : (Real.cos (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : (Real.sin (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : (Real.sin (Real.pi / 4) : ℂ) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs]; norm_num
  have hsc : (Real.sin (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.sin_pi_div_four, Real.cos_pi_div_four, div_mul_div_comm, ← sq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h00 : quantumGeometricTensor sphereBlochEigenstate sphereBlochHam
      sphereBlochEigenval 0 0 0 R₀ = 1 / 4 := by
    rw [hqgt 0 0, fubiniStudyHerm_def, he0_at_R0, h_pd_e0 0]
    simp only [↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
    linear_combination (hc + hs) / 4
  have h11 : quantumGeometricTensor sphereBlochEigenstate sphereBlochHam
      sphereBlochEigenval 0 1 1 R₀ = 1 / 4 := by
    rw [hqgt 1 1, fubiniStudyHerm_def, he0_at_R0, h_pd_e0 1]
    simp only [one_ne_zero, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, map_mul, map_zero, Complex.conj_I,
      Complex.conj_ofReal]
    have hi2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination hs - hs4 +
      ((Real.sin (Real.pi / 4) : ℂ) ^ 4 - (Real.sin (Real.pi / 4) : ℂ) ^ 2) * hi2
  have h01 : quantumGeometricTensor sphereBlochEigenstate sphereBlochHam
      sphereBlochEigenval 0 0 1 R₀ = I / 4 := by
    rw [hqgt 0 1, fubiniStudyHerm_def, he0_at_R0, h_pd_e0 0, h_pd_e0 1]
    simp only [↓reduceIte, one_ne_zero, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
    linear_combination (I / 2) * hsc
  have h_berry :
      berryCurvatureFromConn (berryConnection (sphereBlochEigenstate 0)) 0 1 R₀ = I / 2 := by
    have hb := (quantumGeometricTensor_imag_part_eq_berryCurvature 0 hH_h hH_d (h_orth R₀)
      (Filter.Eventually.of_forall fun x ↦ (h_orth x).1 0) (h_e_cd 0 R₀) heig0 heig_all hnd 0 1).2
    have h10 : quantumGeometricTensor sphereBlochEigenstate sphereBlochHam
        sphereBlochEigenval 0 1 0 R₀ = -(I / 4) := by
      have h := congrArg star (quantumGeometricTensor_conj_symm sphereBlochEigenstate
        sphereBlochEigenval 0 hH_h hH_d 0 1)
      rw [star_star, h01] at h; rw [h]; simp; ring
    rw [hb, h01, h10]; ring
  have h_geom : geomScalarPotential 1 (sphereBlochEigenstate 0) R₀ = 1 / 2 := by
    have hcon := ((quantumGeometricTensor_real_part_posSemidef_and_contraction 0 hH_h hH_d
      (h_orth R₀) he0_d heig0 heig_all hnd).2.2 zero_le_one).1
    rw [← hcon]
    simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.isValue,
      one_mul, zero_ne_one, zero_mul, add_zero, one_ne_zero, zero_add, h00, h11]
    norm_num
  exact ⟨h_herm, h_H_cd, h_orth, h_e_cd, h_eig, h_nondeg, h00, h11, h01,
    by rw [h01]; simp, h_berry, h_geom⟩

end QuantumGeometricTensor

end Papers.arxiv_2208_03001
