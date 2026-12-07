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

public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2208_03001.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic

/-!
# Geometry of Ray Space: Fubini-Study Metric, Density Metric, and Bargmann Invariant

Formalization of Section 4 (ray overlap, Fubini-Study metric, density-matrix trace metric,
symplectic curvature, and time-reversal / Bargmann invariant) of Joseph Samuel, *Born-Oppenheimer
and the Geometry of Ray Space: an application to cold atoms* (`arXiv:2208.03001v2`).

## Main declarations

* `Papers.arxiv_2208_03001.inner_sq_eq_blochVec_dot`, `norm_inner_eq_cos_half_blochAngle`,
  `norm_inner_eq_cos_fubiniStudyDist`, `cos_two_mul_fubiniStudyDist_eq_blochVec_dot`,
  `fubiniStudyDist_eq_half_blochAngle`.
* `Papers.arxiv_2208_03001.fubiniStudyHerm_eq_inner_proj`, `fubiniStudyHerm_conj`,
  `fubiniStudyMetric_symm`, `fubiniStudyMetric_self_eq`, `fubiniStudyHerm_gauge_invariant`,
  `fubiniStudyMetric_posSemidef`, `berryCurvatureFromConn_eq_fubiniStudyHerm_sub`.
* `Papers.arxiv_2208_03001.ketDensityTangent`, `isHermitian_ketDensityTangent`,
  `blochDensityMatrix_blochVec`, `densityMetric_eq_fubiniStudyMetric`,
  `re_inner_partialDeriv_eq_zero_of_norm_eq_one`,
  `densityMetric_partialDeriv_ketBra_eq_fubiniStudy`.
* `Papers.arxiv_2208_03001.bargmannInvariant`, `bargmannInvariant_gauge_invariant`,
  `bargmannInvariant_conj`, `bargmannInvariant_eq_one_or_neg_one_of_real`,
  `berryConnection_eq_zero_of_real`.

## Source correspondence

Corresponds to Section 4 (`mainclean.tex`, lines 310–360, eqs. `fubinistudy1`, `fs`,
`densitymetric`) of `arXiv:2208.03001v2`.

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2208_03001

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Private Algebraic, Pauli, and Calculus Helpers -/

private lemma norm_sq_add_norm_sq_fin_two {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h; exact h.symm

private lemma norm_sq_complex_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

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

private lemma ketBra_mul_ketBra_aux {n : ℕ} (a b c d : EuclideanSpace ℂ (Fin n)) :
    ketBra a b * ketBra c d = ⟪b, c⟫_ℂ • ketBra a d := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma trace_ketBra_aux {n : ℕ} (a b : EuclideanSpace ℂ (Fin n)) :
    (ketBra a b).trace = ⟪b, a⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, ketBra_apply, PiLp.inner_apply, RCLike.inner_apply,
    Complex.star_def]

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

private lemma partialDeriv_star_complex {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ star (f x)) R = star (partialDeriv i f R) := by
  simpa using partialDeriv_comp_clm (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap hf i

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

private lemma partialDeriv_ketBra_eq {d n : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u R) (hv : DifferentiableAt ℝ v R) (i : Fin d) :
    matrixPartialDeriv i (fun x ↦ ketBra (u x) (v x)) R =
      ketBra (partialDeriv i u R) (v R) + ketBra (u R) (partialDeriv i v R) := by
  ext a b
  have hfun : (fun x ↦ ketBra (u x) (v x) a b) = fun x ↦ u x a * star (v x b) := by
    ext x; rw [ketBra_apply]
  rw [matrixPartialDeriv_apply, hfun,
    partialDeriv_mul_complex (differentiableAt_coord_complex hu a)
      (differentiableAt_coord_complex hv b).star i,
    partialDeriv_star_complex (differentiableAt_coord_complex hv b) i,
    partialDeriv_coord_complex hu i a, partialDeriv_coord_complex hv i b,
    Matrix.add_apply, ketBra_apply, ketBra_apply]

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

/-! ### 1. Ray Space Overlap and Fubini-Study / Bloch Distance (§4) -/

section RayOverlapAndDistance

/-- Transition probability formula on the Bloch sphere: for any two unit states `u, v ∈ ℂ²`,
`‖⟪u, v⟫_ℂ‖ ^ 2 = (1 + ⟪blochVec u, blochVec v⟫_ℝ) / 2`. -/
theorem inner_sq_eq_blochVec_dot {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 = (1 + ⟪blochVec u, blochVec v⟫_ℝ) / 2 := by
  have hu_sq := norm_sq_add_norm_sq_fin_two hu
  have hv_sq := norm_sq_add_norm_sq_fin_two hv
  have h_in : ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Complex.star_def]; ring
  have h_bloch : ⟪blochVec u, blochVec v⟫_ℝ =
      (2 * (star (u 0) * u 1).re) * (2 * (star (v 0) * v 1).re) +
      (2 * (star (u 0) * u 1).im) * (2 * (star (v 0) * v 1).im) +
      (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, blochVec_apply_zero,
      blochVec_apply_one, blochVec_apply_two, conj_trivial]; ring
  rw [h_in, h_bloch, norm_sq_complex_eq_re_sq_add_im_sq]
  simp only [norm_sq_complex_eq_re_sq_add_im_sq] at hu_sq hv_sq ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [hu_sq, hv_sq]

/-- Half-angle overlap identity (`mainclean.tex`, line 318): if `θ ∈ [0, π]` is the angle
between the Bloch vectors `blochVec u` and `blochVec v`, then `‖⟪u, v⟫_ℂ‖ = cos(θ / 2)`. -/
theorem norm_inner_eq_cos_half_blochAngle {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hcos : Real.cos θ = ⟪blochVec u, blochVec v⟫_ℝ) :
    ‖⟪u, v⟫_ℂ‖ = Real.cos (θ / 2) := by
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hcos_sq : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)
    linarith
  have hsq : ‖⟪u, v⟫_ℂ‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
    rw [inner_sq_eq_blochVec_dot hu hv, ← hcos, hcos_sq]
  nlinarith [norm_nonneg ⟪u, v⟫_ℂ, hcos_nonneg]

/-- The Hermitian overlap `‖⟪u, v⟫_ℂ‖` equals `cos(d_FS([u], [v]))` in `ℂℙ¹`. -/
theorem norm_inner_eq_cos_fubiniStudyDist {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ = Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (TauCeti.ComplexProjectiveSpace.mk 1 ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
      (TauCeti.ComplexProjectiveSpace.mk 1 ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩)) := by
  rw [TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk]

/-- Double the Fubini-Study distance on `ℂℙ¹` has cosine equal to the Bloch-sphere dot
product `⟪blochVec u, blochVec v⟫_ℝ`. -/
theorem cos_two_mul_fubiniStudyDist_eq_blochVec_dot {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (2 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (TauCeti.ComplexProjectiveSpace.mk 1 ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
      (TauCeti.ComplexProjectiveSpace.mk 1 ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩)) =
      ⟪blochVec u, blochVec v⟫_ℝ := by
  rw [Real.cos_two_mul, ← norm_inner_eq_cos_fubiniStudyDist hu hv,
    inner_sq_eq_blochVec_dot hu hv]; ring

/-- The Fubini-Study distance on `ℂℙ¹` is half the geodesic angle `θ` on the Bloch sphere `S²`
(`mainclean.tex`, line 312 & 318): `d_FS([u], [v]) = θ / 2`. -/
theorem fubiniStudyDist_eq_half_blochAngle {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hcos : Real.cos θ = ⟪blochVec u, blochVec v⟫_ℝ) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (TauCeti.ComplexProjectiveSpace.mk 1 ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
      (TauCeti.ComplexProjectiveSpace.mk 1 ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩) = θ / 2 := by
  set p := TauCeti.ComplexProjectiveSpace.mk 1 ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  set q := TauCeti.ComplexProjectiveSpace.mk 1 ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have h2d_mem : 2 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q],
      by linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q]⟩
  have hcos_eq :
      Real.cos (2 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) = Real.cos θ := by
    rw [cos_two_mul_fubiniStudyDist_eq_blochVec_dot hu hv, hcos]
  linarith [Real.strictAntiOn_cos.injOn h2d_mem hθ hcos_eq]

end RayOverlapAndDistance

/-! ### 2. Fubini-Study Metric, Symplectic Curvature, and Gauge Invariance (§4) -/

section FubiniStudyMetricProperties

/-- When `‖ψ‖ = 1`, `fubiniStudyHerm ψ δ₁ δ₂` equals the inner product of the orthogonal
projections `δₖ - ⟨ψ | δₖ⟩ ψ`. -/
theorem fubiniStudyHerm_eq_inner_proj {n : ℕ} {ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) :
    fubiniStudyHerm ψ δ₁ δ₂ = ⟪δ₁ - ⟪ψ, δ₁⟫_ℂ • ψ, δ₂ - ⟪ψ, δ₂⟫_ℂ • ψ⟫_ℂ := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  rw [fubiniStudyHerm_def, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hψψ]
  simp only [starRingEnd_apply, ← inner_conj_symm ψ δ₁]; ring

/-- Conjugate symmetry of the Hermitian Fubini-Study form:
`star (fubiniStudyHerm ψ δ₁ δ₂) = fubiniStudyHerm ψ δ₂ δ₁`. -/
theorem fubiniStudyHerm_conj {n : ℕ} (ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)) :
    star (fubiniStudyHerm ψ δ₁ δ₂) = fubiniStudyHerm ψ δ₂ δ₁ := by
  rw [fubiniStudyHerm_def, fubiniStudyHerm_def, star_sub, star_mul]
  simp only [Complex.star_def, inner_conj_symm]

/-- Symmetry of the Riemannian Fubini-Study metric:
`fubiniStudyMetric ψ δ₁ δ₂ = fubiniStudyMetric ψ δ₂ δ₁`. -/
theorem fubiniStudyMetric_symm {n : ℕ} (ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyMetric ψ δ₁ δ₂ = fubiniStudyMetric ψ δ₂ δ₁ := by
  rw [fubiniStudyMetric_def, fubiniStudyMetric_def, ← fubiniStudyHerm_conj ψ δ₂ δ₁,
    Complex.star_def, Complex.conj_re]

/-- Diagonal evaluation of `fubiniStudyHerm`:
`fubiniStudyHerm ψ δ δ = ‖δ‖² - ‖⟨ψ | δ⟩‖²` (as a real number in `ℂ`). -/
theorem fubiniStudyHerm_self_eq {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyHerm ψ δ δ = ((‖δ‖ ^ 2 - ‖⟪ψ, δ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fubiniStudyHerm_def, inner_self_eq_norm_sq_to_K, ← inner_conj_symm ψ δ, ← Complex.star_def,
    mul_comm, star_mul_self_complex, norm_star]
  simp only [Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_pow]

/-- The diagonal Fubini-Study Hermitian form has zero imaginary part. -/
theorem fubiniStudyHerm_self_im {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) :
    (fubiniStudyHerm ψ δ δ).im = 0 := by rw [fubiniStudyHerm_self_eq, Complex.ofReal_im]

/-- Diagonal evaluation of `fubiniStudyMetric` (`mainclean.tex`, eq. `fubinistudy1`):
`fubiniStudyMetric ψ δ δ = ‖δ‖ ^ 2 - ‖⟪ψ, δ⟫_ℂ‖ ^ 2`. -/
theorem fubiniStudyMetric_self_eq {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyMetric ψ δ δ = ‖δ‖ ^ 2 - ‖⟪ψ, δ⟫_ℂ‖ ^ 2 := by
  rw [fubiniStudyMetric_def, fubiniStudyHerm_self_eq, Complex.ofReal_re]

/-- When `‖ψ‖ = 1`, `fubiniStudyMetric ψ δ δ = ‖δ - ⟪ψ, δ⟫_ℂ • ψ‖ ^ 2`. -/
theorem fubiniStudyMetric_self_eq_norm_sq_sub {n : ℕ} {ψ δ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) : fubiniStudyMetric ψ δ δ = ‖δ - ⟪ψ, δ⟫_ℂ • ψ‖ ^ 2 := by
  rw [fubiniStudyMetric_def, fubiniStudyHerm_eq_inner_proj hψ, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Positivity of the Fubini-Study metric at any unit vector `ψ`. -/
theorem fubiniStudyMetric_self_nonneg {n : ℕ} {ψ δ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    0 ≤ fubiniStudyMetric ψ δ δ := by
  rw [fubiniStudyMetric_self_eq_norm_sq_sub hψ]; exact sq_nonneg _

/-- Exact degeneracy criterion for `fubiniStudyMetric`: at a unit vector `ψ`,
`fubiniStudyMetric ψ δ δ = 0` if and only if `δ ∈ ℂ • ψ`. -/
theorem fubiniStudyMetric_self_eq_zero_iff {n : ℕ} {ψ δ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) : fubiniStudyMetric ψ δ δ = 0 ↔ ∃ c : ℂ, δ = c • ψ := by
  rw [fubiniStudyMetric_self_eq_norm_sq_sub hψ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ⟨⟪ψ, δ⟫_ℂ, h⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  rw [hc, inner_smul_right, hψψ, mul_one]

/-- Projective subspace characterization of vanishing Fubini-Study norm:
`fubiniStudyMetric ψ δ δ = 0 ↔ δ ∈ Submodule.span ℂ {ψ}`. -/
theorem fubiniStudyMetric_self_eq_zero_iff_mem_span {n : ℕ} {ψ δ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) : fubiniStudyMetric ψ δ δ = 0 ↔ δ ∈ Submodule.span ℂ {ψ} := by
  rw [fubiniStudyMetric_self_eq_zero_iff hψ, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩⟩

/-- General gauge invariance of `fubiniStudyHerm` under unit phase multiplication `c • ψ` and
arbitrary vertical shifts `c • (δₖ + zₖ • ψ)` along `ψ`. -/
theorem fubiniStudyHerm_gauge_invariant_general {n : ℕ} {ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) {c : ℂ} (hc : ‖c‖ = 1) (z₁ z₂ : ℂ) :
    fubiniStudyHerm (c • ψ) (c • (δ₁ + z₁ • ψ)) (c • (δ₂ + z₂ • ψ)) =
      fubiniStudyHerm ψ δ₁ δ₂ := by
  have hcψ : ‖c • ψ‖ = 1 := by rw [norm_smul, hc, hψ, mul_one]
  have hcc : star c * c = 1 := by rw [star_mul_self_complex, hc]; norm_num
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hproj (δ : EuclideanSpace ℂ (Fin n)) (z : ℂ) :
      c • (δ + z • ψ) - ⟪c • ψ, c • (δ + z • ψ)⟫_ℂ • (c • ψ) = c • (δ - ⟪ψ, δ⟫_ℂ • ψ) := by
    rw [inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, hψψ, mul_one,
      ← mul_assoc, starRingEnd_apply, hcc, one_mul, smul_smul, mul_comm (⟪ψ, δ⟫_ℂ + z) c,
      ← smul_smul, ← smul_sub, add_smul, add_sub_add_right_eq_sub]
  rw [fubiniStudyHerm_eq_inner_proj hcψ, fubiniStudyHerm_eq_inner_proj hψ, hproj δ₁ z₁,
    hproj δ₂ z₂, inner_smul_left, inner_smul_right, ← mul_assoc, starRingEnd_apply, hcc, one_mul]

/-- Gauge invariance of `fubiniStudyHerm` (`mainclean.tex`, §4, line 334): invariant under
phase change `ψ ↦ e^{iα} ψ` and tangent lift `δₖ ↦ e^{iα}(δₖ + i aₖ ψ)`. -/
theorem fubiniStudyHerm_gauge_invariant {n : ℕ} {ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) (α a₁ a₂ : ℝ) :
    let u := Complex.exp (I * α)
    fubiniStudyHerm (u • ψ) (u • (δ₁ + ((I * a₁ : ℂ) • ψ)))
      (u • (δ₂ + ((I * a₂ : ℂ) • ψ))) = fubiniStudyHerm ψ δ₁ δ₂ := by
  intro u
  have hu : ‖u‖ = 1 := by simp only [u, mul_comm I]; exact Complex.norm_exp_ofReal_mul_I α
  exact fubiniStudyHerm_gauge_invariant_general hψ hu (I * a₁ : ℂ) (I * a₂ : ℂ)

/-- Gauge invariance of the Riemannian Fubini-Study metric `fubiniStudyMetric`. -/
theorem fubiniStudyMetric_gauge_invariant {n : ℕ} {ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) (α a₁ a₂ : ℝ) :
    let u := Complex.exp (I * α)
    fubiniStudyMetric (u • ψ) (u • (δ₁ + ((I * a₁ : ℂ) • ψ)))
      (u • (δ₂ + ((I * a₂ : ℂ) • ψ))) = fubiniStudyMetric ψ δ₁ δ₂ := by
  intro u; rw [fubiniStudyMetric_def, fubiniStudyMetric_def, fubiniStudyHerm_gauge_invariant]
  exact hψ

/-- For any unit vector `ψ` and tangent family `δ : Fin d → ℂⁿ`, the Gram matrix
`γᵢⱼ = fubiniStudyMetric ψ (δ i) (δ j)` is positive semidefinite. -/
theorem fubiniStudyMetric_posSemidef {d n : ℕ} {ψ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) (δ : Fin d → EuclideanSpace ℂ (Fin n)) :
    (Matrix.of fun i j ↦ fubiniStudyMetric ψ (δ i) (δ j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [fubiniStudyMetric_symm], fun c ↦ ?_⟩
  let w : Fin d → EuclideanSpace ℂ (Fin n) := fun i ↦ δ i - ⟪ψ, δ i⟫_ℂ • ψ
  have hsq : ((‖∑ i : Fin d, (c i : ℂ) • w i‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ i : Fin d, (c i : ℂ) • w i, ∑ j : Fin d, (c j : ℂ) • w j⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hre := congrArg Complex.re hsq
  rw [Complex.ofReal_re, sum_inner, Complex.re_sum] at hre
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j ↦ fubiniStudyMetric ψ (δ i) (δ j)) *ᵥ c) =
      ‖∑ i : Fin d, (c i : ℂ) • w i‖ ^ 2 := by
    rw [hre]
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, Finset.mul_sum,
      inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
      fubiniStudyMetric_def, fubiniStudyHerm_eq_inner_proj hψ]; ring
  rw [hquad]; exact sq_nonneg _

/-- For a `C¹`-normalized state family `ψ` near `R`, `Re⟨ψ(R) | ∂ᵢ ψ(R)⟩ = 0`. -/
theorem re_inner_partialDeriv_eq_zero_of_norm_eq_one {d n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ᶠ x in 𝓝 R, ‖ψ x‖ = 1) (hdiff : DifferentiableAt ℝ ψ R) (i : Fin d) :
    (⟪ψ R, partialDeriv i ψ R⟫_ℂ).re = 0 := by
  have hconst : ∀ᶠ x in 𝓝 R, ⟪ψ x, ψ x⟫_ℂ = (1 : ℂ) := by
    filter_upwards [hnorm] with x hx; rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
  have hpd : partialDeriv i (fun x ↦ ⟪ψ x, ψ x⟫_ℂ) R = 0 := by
    rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq hconst,
      (hasFDerivAt_const (1 : ℂ) R).fderiv, zero_apply]
  rw [partialDeriv_inner_eq hdiff hdiff i] at hpd
  have hre := congrArg Complex.re hpd
  rw [← inner_conj_symm (partialDeriv i ψ R) (ψ R), Complex.add_re, Complex.conj_re,
    Complex.zero_re] at hre
  linarith

/-- Symplectic form on ray space equals the Berry curvature (`mainclean.tex`, §4, line 343):
for a `C²` unit state family `ψ`, `∂ᵢ Aⱼ - ∂ⱼ Aᵢ` equals the antisymmetric part of the
Fubini-Study Hermitian form `fubiniStudyHerm ψ (∂ᵢ ψ) (∂ⱼ ψ) - fubiniStudyHerm ψ (∂ⱼ ψ) (∂ᵢ ψ)`
(which equals `2i Im fubiniStudyHerm`). -/
theorem berryCurvatureFromConn_eq_fubiniStudyHerm_sub {d n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ᶠ x in 𝓝 R, ‖ψ x‖ = 1) (hψ_c2 : ContDiffAt ℝ 2 ψ R) (i j : Fin d) :
    berryCurvatureFromConn (berryConnection ψ) i j R =
      fubiniStudyHerm (ψ R) (partialDeriv i ψ R) (partialDeriv j ψ R) -
        fubiniStudyHerm (ψ R) (partialDeriv j ψ R) (partialDeriv i ψ R) := by
  have hψ_diff : DifferentiableAt ℝ ψ R := hψ_c2.differentiableAt (by simp)
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hψ_c2 with ⟨f', ⟨u, hu, hfu⟩, hf'⟩
  have hpd_diff (k : Fin d) : DifferentiableAt ℝ (partialDeriv k ψ) R := by
    have heq : ∀ᶠ x in 𝓝 R,
        partialDeriv k ψ x = f' x (EuclideanSpace.basisFun (Fin d) ℝ k) :=
      Filter.eventually_of_mem hu fun x hx ↦ by rw [partialDeriv_def, (hfu x hx).fderiv]
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace.basisFun (Fin d) ℝ k)).differentiableAt.comp R
        (hf'.differentiableAt (by simp))).congr_of_eventuallyEq heq
  have hconn (a b : Fin d) : partialDeriv a (berryConnection ψ b) R =
      ⟪partialDeriv a ψ R, partialDeriv b ψ R⟫_ℂ +
        ⟪ψ R, partialDeriv a (partialDeriv b ψ) R⟫_ℂ := by
    have hfun : berryConnection ψ b = fun x ↦ ⟪ψ x, partialDeriv b ψ x⟫_ℂ := by
      ext x; exact berryConnection_def ψ b x
    rw [hfun]; exact partialDeriv_inner_eq hψ_diff (hpd_diff b) a
  have hanti (k : Fin d) :
      ⟪partialDeriv k ψ R, ψ R⟫_ℂ = -⟪ψ R, partialDeriv k ψ R⟫_ℂ := by
    have hre := re_inner_partialDeriv_eq_zero_of_norm_eq_one hnorm hψ_diff k
    rw [← inner_conj_symm (partialDeriv k ψ R) (ψ R)]
    apply Complex.ext <;> simp [-inner_conj_symm, hre]
  rw [berryCurvatureFromConn_def, hconn i j, hconn j i, partialDeriv_comm_of_contDiffAt hψ_c2 i j,
    fubiniStudyHerm_def, fubiniStudyHerm_def, hanti i, hanti j]
  ring

end FubiniStudyMetricProperties

/-! ### 3. Density-Matrix Trace Metric Identity (§4, eq. `densitymetric`) -/

section DensityMatrixMetric

/-- Tangent vector `ρ̇ = |δ⟩⟨ψ| + |ψ⟩⟨δ|` at a pure density matrix `ρ = |ψ⟩⟨ψ|`. -/
def ketDensityTangent {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  ketBra δ ψ + ketBra ψ δ

/-- Definitional expansion of `ketDensityTangent`. -/
theorem ketDensityTangent_def {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) :
    ketDensityTangent ψ δ = ketBra δ ψ + ketBra ψ δ := by rfl

/-- Entrywise evaluation of `ketDensityTangent`. -/
@[simp] theorem ketDensityTangent_apply {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    ketDensityTangent ψ δ i j = δ i * star (ψ j) + ψ i * star (δ j) := by
  simp [ketDensityTangent_def]

/-- `ketDensityTangent ψ δ` is Hermitian. -/
theorem isHermitian_ketDensityTangent {n : ℕ} (ψ δ : EuclideanSpace ℂ (Fin n)) :
    (ketDensityTangent ψ δ).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, add_comm, mul_comm]

/-- Pure-state density matrix identity on `ℂ²`: for unit `u`, `blochDensityMatrix (blochVec u)`
equals `ketBra u u`. -/
theorem blochDensityMatrix_blochVec {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    blochDensityMatrix (blochVec u) = ketBra u u := by
  have hu_sq := norm_sq_add_norm_sq_fin_two hu
  have hdiag (k : Fin 2) : u k * star (u k) = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, star_mul_self_complex]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    simp only [blochDensityMatrix_apply, pauli_zero_zero, pauli_zero_one, pauli_one_zero,
      pauli_one_one, Matrix.one_apply, blochVec_apply_zero, blochVec_apply_one,
      blochVec_apply_two, ketBra_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [hdiag 0, show (1 / 2 : ℂ) * (1 + ((‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) * (1 + (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2)) : ℝ) : ℂ) by push_cast; ring]
    congr 1; linarith [hu_sq]
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · rw [hdiag 1, show (1 / 2 : ℂ) * (1 + -((‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) * (1 - (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2)) : ℝ) : ℂ) by push_cast; ring]
    congr 1; linarith [hu_sq]

/-- Complex trace identity for density-matrix tangent vectors (`mainclean.tex`, eq.
`densitymetric`): when `‖ψ‖ = 1` and `Re⟨ψ | δ₁⟩ = Re⟨ψ | δ₂⟩ = 0`,
`(1 / 2) * Tr(ρ̇₁ ρ̇₂) = fubiniStudyMetric ψ δ₁ δ₂`. -/
theorem trace_ketDensityTangent_mul_eq {n : ℕ} {ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) (h₁ : (⟪ψ, δ₁⟫_ℂ).re = 0) (h₂ : (⟪ψ, δ₂⟫_ℂ).re = 0) :
    (1 / 2 : ℂ) * (ketDensityTangent ψ δ₁ * ketDensityTangent ψ δ₂).trace =
      ((fubiniStudyMetric ψ δ₁ δ₂ : ℝ) : ℂ) := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hmul : ketDensityTangent ψ δ₁ * ketDensityTangent ψ δ₂ =
      ⟪ψ, δ₂⟫_ℂ • ketBra δ₁ ψ + ⟪ψ, ψ⟫_ℂ • ketBra δ₁ δ₂ +
        ⟪δ₁, δ₂⟫_ℂ • ketBra ψ ψ + ⟪δ₁, ψ⟫_ℂ • ketBra ψ δ₂ := by
    rw [ketDensityTangent_def, ketDensityTangent_def, mul_add, add_mul, add_mul,
      ketBra_mul_ketBra_aux, ketBra_mul_ketBra_aux, ketBra_mul_ketBra_aux,
      ketBra_mul_ketBra_aux]
    abel
  rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_ketBra_aux, trace_ketBra_aux,
    trace_ketBra_aux, trace_ketBra_aux, hψψ, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    one_mul, mul_one]
  have him (δ : EuclideanSpace ℂ (Fin n)) (h : (⟪ψ, δ⟫_ℂ).re = 0) :
      ⟪ψ, δ⟫_ℂ = I * ((⟪ψ, δ⟫_ℂ).im : ℂ) ∧ ⟪δ, ψ⟫_ℂ = -(I * ((⟪ψ, δ⟫_ℂ).im : ℂ)) := by
    refine ⟨by apply Complex.ext <;> simp [h], ?_⟩
    rw [← inner_conj_symm δ ψ]; apply Complex.ext <;> simp [-inner_conj_symm, h]
  rcases him δ₁ h₁ with ⟨h1a, h1b⟩; rcases him δ₂ h₂ with ⟨h2a, h2b⟩
  rw [fubiniStudyMetric_def, fubiniStudyHerm_def, ← inner_conj_symm δ₂ δ₁, h1a, h1b, h2a, h2b]
  apply Complex.ext <;>
    simp [-inner_conj_symm, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im];
    ring

/-- Density-matrix trace metric identity (`mainclean.tex`, eq. `densitymetric`):
`densityMetric (ketDensityTangent ψ δ₁) (ketDensityTangent ψ δ₂) = fubiniStudyMetric ψ δ₁ δ₂`
whenever `‖ψ‖ = 1` and `Re⟨ψ | δ₁⟩ = Re⟨ψ | δ₂⟩ = 0`. -/
theorem densityMetric_eq_fubiniStudyMetric {n : ℕ} {ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) (h₁ : (⟪ψ, δ₁⟫_ℂ).re = 0) (h₂ : (⟪ψ, δ₂⟫_ℂ).re = 0) :
    densityMetric (ketDensityTangent ψ δ₁) (ketDensityTangent ψ δ₂) =
      fubiniStudyMetric ψ δ₁ δ₂ := by
  rw [densityMetric_def, trace_ketDensityTangent_mul_eq hψ h₁ h₂, Complex.ofReal_re]

/-- Spatial derivative of `ρ(x) = |ψ(x)⟩⟨ψ(x)|` is `ketDensityTangent (ψ R) (∂ᵢ ψ R)`. -/
theorem matrixPartialDeriv_ketBra_self {d n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ ψ R) (i : Fin d) :
    matrixPartialDeriv i (fun x ↦ ketBra (ψ x) (ψ x)) R =
      ketDensityTangent (ψ R) (partialDeriv i ψ R) := by
  rw [partialDeriv_ketBra_eq hdiff hdiff i, ketDensityTangent_def]

/-- For a differentiable unit state family `ψ` near `R`, the density-matrix pullback metric
of `ρ = |ψ⟩⟨ψ|` coincides with the Fubini-Study metric. -/
theorem densityMetric_partialDeriv_ketBra_eq_fubiniStudy {d n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ᶠ x in 𝓝 R, ‖ψ x‖ = 1) (hdiff : DifferentiableAt ℝ ψ R) (i j : Fin d) :
    densityMetric (matrixPartialDeriv i (fun x ↦ ketBra (ψ x) (ψ x)) R)
      (matrixPartialDeriv j (fun x ↦ ketBra (ψ x) (ψ x)) R) =
      fubiniStudyMetric (ψ R) (partialDeriv i ψ R) (partialDeriv j ψ R) := by
  rw [matrixPartialDeriv_ketBra_self hdiff i, matrixPartialDeriv_ketBra_self hdiff j]
  exact densityMetric_eq_fubiniStudyMetric hnorm.self_of_nhds
    (re_inner_partialDeriv_eq_zero_of_norm_eq_one hnorm hdiff i)
    (re_inner_partialDeriv_eq_zero_of_norm_eq_one hnorm hdiff j)

end DensityMatrixMetric

/-! ### 4. Time-Reversal Symmetry and the Bargmann Invariant (§4, lines 352–358) -/

section BargmannAndTimeReversal

/-- The three-state Bargmann invariant `Δ₃(ψ₁, ψ₂, ψ₃) = ⟨ψ₁ | ψ₂⟩ ⟨ψ₂ | ψ₃⟩ ⟨ψ₃ | ψ₁⟩`
(`mainclean.tex`, §4, line 354), equal to `Tr(|ψ₁⟩⟨ψ₁| |ψ₂⟩⟨ψ₂| |ψ₃⟩⟨ψ₃|)`. -/
noncomputable def bargmannInvariant {n : ℕ}
    (ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ

/-- Definitional expansion of `bargmannInvariant`. -/
theorem bargmannInvariant_def {n : ℕ} (ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin n)) :
    bargmannInvariant ψ₁ ψ₂ ψ₃ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ := by rfl

/-- Projective density-matrix trace formula for the Bargmann invariant:
`bargmannInvariant ψ₁ ψ₂ ψ₃ = Tr(|ψ₁⟩⟨ψ₁| |ψ₂⟩⟨ψ₂| |ψ₃⟩⟨ψ₃|)`. -/
theorem bargmannInvariant_eq_trace_ketBra {n : ℕ} (ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin n)) :
    bargmannInvariant ψ₁ ψ₂ ψ₃ =
      (ketBra ψ₁ ψ₁ * ketBra ψ₂ ψ₂ * ketBra ψ₃ ψ₃).trace := by
  rw [ketBra_mul_ketBra_aux, Matrix.smul_mul, ketBra_mul_ketBra_aux, smul_smul,
    Matrix.trace_smul, trace_ketBra_aux, smul_eq_mul, bargmannInvariant_def]

/-- Ray-space gauge invariance of `bargmannInvariant` under independent unimodular phase
rotations `cₖ • ψₖ` (`‖cₖ‖ = 1`). -/
theorem bargmannInvariant_gauge_invariant {n : ℕ} {ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin n)}
    {c₁ c₂ c₃ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1) (hc₃ : ‖c₃‖ = 1) :
    bargmannInvariant (c₁ • ψ₁) (c₂ • ψ₂) (c₃ • ψ₃) = bargmannInvariant ψ₁ ψ₂ ψ₃ := by
  have h1 : star c₁ * c₁ = 1 := by rw [star_mul_self_complex, hc₁]; norm_num
  have h2 : star c₂ * c₂ = 1 := by rw [star_mul_self_complex, hc₂]; norm_num
  have h3 : star c₃ * c₃ = 1 := by rw [star_mul_self_complex, hc₃]; norm_num
  rw [bargmannInvariant_def, bargmannInvariant_def, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    starRingEnd_apply, starRingEnd_apply]
  calc (star c₁ * (c₂ * ⟪ψ₁, ψ₂⟫_ℂ)) * (star c₂ * (c₃ * ⟪ψ₂, ψ₃⟫_ℂ)) *
        (star c₃ * (c₁ * ⟪ψ₃, ψ₁⟫_ℂ))
      = (star c₁ * c₁) * (star c₂ * c₂) * (star c₃ * c₃) *
          (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ) := by ring
    _ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ := by rw [h1, h2, h3]; ring

/-- Anti-unitary time reversal (coordinatewise conjugation `star`) conjugates the Bargmann
invariant: `bargmannInvariant (T ψ₁) (T ψ₂) (T ψ₃) = star (bargmannInvariant ψ₁ ψ₂ ψ₃)`. -/
theorem bargmannInvariant_conj {n : ℕ} (ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin n)) :
    let T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun u ↦ WithLp.toLp 2 (fun i ↦ star (u i))
    bargmannInvariant (T ψ₁) (T ψ₂) (T ψ₃) = star (bargmannInvariant ψ₁ ψ₂ ψ₃) := by
  intro T
  have hinner (u v : EuclideanSpace ℂ (Fin n)) : ⟪T u, T v⟫_ℂ = star ⟪u, v⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, map_sum, map_mul, T]
  rw [bargmannInvariant_def, bargmannInvariant_def, hinner, hinner, hinner, star_mul, star_mul]
  ring

/-- For time-reversal-invariant (real) states, the Bargmann invariant is real, so whenever the
normalized Pancharatnam phase `z` has unit modulus it can only take the topological values
`±1` (`mainclean.tex`, lines 355–358). -/
theorem bargmannInvariant_eq_one_or_neg_one_of_real {n : ℕ}
    {ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin n)}
    (h₁ : ∀ i, (ψ₁ i).im = 0) (h₂ : ∀ i, (ψ₂ i).im = 0) (h₃ : ∀ i, (ψ₃ i).im = 0) :
    (bargmannInvariant ψ₁ ψ₂ ψ₃).im = 0 ∧
      (∀ z : ℂ, z.im = 0 → ‖z‖ = 1 → z = 1 ∨ z = -1) := by
  have him_inner (u v : EuclideanSpace ℂ (Fin n))
      (hu : ∀ i, (u i).im = 0) (hv : ∀ i, (v i).im = 0) : (⟪u, v⟫_ℂ).im = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, hu, hv]
    simp
  refine ⟨?_, fun z hzim hzn ↦ ?_⟩
  · have h12 := him_inner ψ₁ ψ₂ h₁ h₂
    have h23 := him_inner ψ₂ ψ₃ h₂ h₃
    have h31 := him_inner ψ₃ ψ₁ h₃ h₁
    rw [bargmannInvariant_def]
    simp [Complex.mul_im, Complex.mul_re, h12, h23, h31]
  · have hsq : z.re ^ 2 = 1 := by
      have h := norm_sq_complex_eq_re_sq_add_im_sq z
      rw [hzn, hzim] at h; linarith
    rcases sq_eq_one_iff.mp hsq with hre | hre
    · left; exact Complex.ext hre hzim
    · right; exact Complex.ext hre (by simpa using hzim)

/-- For a real-valued (time-reversal-invariant) `C¹` unit state family `ψ`, the Berry
connection `Aᵢ = ⟨ψ | ∂ᵢ ψ⟩` vanishes identically (`mainclean.tex`, lines 355–358). -/
theorem berryConnection_eq_zero_of_real {d n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ᶠ x in 𝓝 R, ‖ψ x‖ = 1) (hdiff : DifferentiableAt ℝ ψ R)
    (hreal : ∀ x a, (ψ x a).im = 0) (i : Fin d) :
    berryConnection ψ i R = 0 := by
  have hre : (berryConnection ψ i R).re = 0 :=
    berryConnection_def ψ i R ▸ re_inner_partialDeriv_eq_zero_of_norm_eq_one hnorm hdiff i
  have him_pd (a : Fin n) : (partialDeriv i ψ R a).im = 0 := by
    rw [← partialDeriv_coord_complex hdiff i a]
    have hfun : (fun x ↦ ψ x a) = fun x ↦ Complex.ofRealCLM (ψ x a).re := by
      ext x; apply Complex.ext <;> simp [hreal x a]
    have hre_diff : DifferentiableAt ℝ (fun x ↦ (ψ x a).re) R :=
      Complex.reCLM.differentiableAt.comp R (differentiableAt_coord_complex hdiff a)
    rw [hfun, partialDeriv_comp_clm Complex.ofRealCLM hre_diff i]; simp
  have him : (berryConnection ψ i R).im = 0 := by
    rw [berryConnection_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, hreal R, him_pd]
    simp
  exact Complex.ext hre him

end BargmannAndTimeReversal

end Papers.arxiv_2208_03001
