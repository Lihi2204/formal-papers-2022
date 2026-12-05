module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03001.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Spin-1/2 Toy Model and Reduced Hamiltonian (Sections 1–3)

This module formalizes Sections 1–3 of Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray
Space: an application to cold atoms* (`arXiv:2208.03001v1`), under standard Lean axioms.

## Main results

* Rank-one `ketBra` algebra and global spin-1/2 projector identities (`ketBra_toEuclideanLin`,
  `ketBra_mul_ketBra`, `ketBra_conjTranspose`, `trace_ketBra`, `projPlus_sq`, `projMinus_sq`,
  `projPlus_add_projMinus`, `projPlus_mul_projMinus`, `projMinus_mul_projPlus`,
  `partialDeriv_projPlus_comm`, `partialDeriv_projMinus_comm`).
* Bloch-Pauli correspondence and fast Hamiltonian spectrum (`norm_blochVec_sq`,
  `ketBra_self_eq_blochDensityMatrix`, `pauliHam_sq`, `pauliHam_eigen_neg_iff`,
  `pauliHam_eigen_pos_iff`, `pauliHam_distinct_eigenvalues_and_ortho`,
  `exists_eigenbasis_pauliHam`).
* Local unitary transformation and flat `U(n)` gauge connection (`conj_pauliHam_unitary`,
  `unitaryGaugeField_skewHerm`, `unitary_conj_partialDeriv`, `transformed_totalHam_eq`,
  `unitaryGaugeField_flat`).
* Reduced Hamiltonian splitting, Berry connection, and geometric scalar potential
  (`berryConnection_eq_gauge_entry`, `berryConnection_re_eq_zero`,
  `covariantDeriv_projPlus_split`, `gauge_projMinus_gauge_eq_geom`,
  `gauge_projMinus_gauge_eq_ortho_proj`, `reduced_hamiltonian_identity`,
  `geomScalarPotential_nonneg`, `geomScalarPotential_eq_zero_iff_collinear`,
  `geomScalarPotential_eq_bloch`, `geomScalarPotentialBloch_eq_zero_on_connected_iff`,
  `toyModel_nonvacuous`).

## Source correspondence

Corresponds to Sections 1–3 (eqs. `(hamiltonian)`–`(geometricscalarpotential)`) of
`mainclean.tex` (`arXiv:2208.03001v1`).

## Formalization Notes

None for Sections 1–3.
-/

public section

namespace Papers.arxiv_2208_03001

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Private Algebraic and Calculus Helpers -/

section Helpers

private lemma complex_re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma star_mul_self_eq_norm_sq (w : ℂ) : star w * w = (‖w‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_sq_add_norm_sq_of_norm_eq_one {u : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h; exact h.symm

private lemma toEuclideanLin_mul_apply {m n o : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin o) ℂ) (v : EuclideanSpace ℂ (Fin o)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin v = v := by simp [toEuclideanLin, toLpLin_one]

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = ⟪Aᴴ.toEuclideanLin x, y⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma inner_toEuclideanLin_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (y : EuclideanSpace ℂ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma partialDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (c : F) (R : EuclideanSpace ℝ (Fin d)) : partialDeriv i (fun _ ↦ c) R = 0 := by
  simp [partialDeriv_def]

private lemma partialDeriv_add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) :
    partialDeriv i (fun x ↦ f x + g x) R = partialDeriv i f R + partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, fderiv_fun_add hf hg]; rfl

private lemma partialDeriv_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) :
    partialDeriv i (fun x ↦ f x - g x) R = partialDeriv i f R - partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, fderiv_fun_sub hf hg]; rfl

private lemma partialDeriv_smul_complex {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (i : Fin d)
    {c : EuclideanSpace ℝ (Fin d) → ℂ} {f : EuclideanSpace ℝ (Fin d) → F}
    {R : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c R) (hf : DifferentiableAt ℝ f R) :
    partialDeriv i (fun x ↦ c x • f x) R = partialDeriv i c R • f R + c R • partialDeriv i f R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, fderiv_fun_smul hc hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; rw [add_comm]

private lemma partialDeriv_mul_complex {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) :
    partialDeriv i (fun x ↦ f x * g x) R = partialDeriv i f R * g R + f R * partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma partialDeriv_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d)
    {f : ι → EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) R) :
    partialDeriv i (fun x ↦ ∑ k ∈ s, f k x) R = ∑ k ∈ s, partialDeriv i (f k) R := by
  rw [partialDeriv_def, fderiv_fun_sum hf]; simp [partialDeriv_def]

private lemma partialDeriv_star_complex {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d) :
    partialDeriv i (fun x ↦ star (f x)) R = star (partialDeriv i f R) := by
  rw [partialDeriv_def, partialDeriv_def, fderiv_star]; rfl

private lemma partialDeriv_clm_comp {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → E} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) :
    partialDeriv i (fun x ↦ L (f x)) R = L (partialDeriv i f R) := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (L ∘ f) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(L.hasFDerivAt.comp R hf.hasFDerivAt).fderiv]; rfl

private lemma partialDeriv_congr_nhds {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (h : f =ᶠ[𝓝 R] g) : partialDeriv i f R = partialDeriv i g R := by
  simp only [partialDeriv_def]; rw [h.fderiv_eq]

private lemma partialDeriv_euclideanSpace_apply {d n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace 𝕜 (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (a : Fin n) :
    partialDeriv i f R a = partialDeriv i (fun x ↦ f x a) R := by
  let proj : EuclideanSpace 𝕜 (Fin n) →L[ℝ] 𝕜 :=
    (PiLp.proj 2 (fun _ : Fin n ↦ 𝕜) a : EuclideanSpace 𝕜 (Fin n) →L[𝕜] 𝕜).restrictScalars ℝ
  exact (partialDeriv_clm_comp proj i hf).symm

private lemma partialDeriv_norm_sq_complex {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) :
    partialDeriv i (fun x ↦ ‖f x‖ ^ 2) R = 2 * (star (f R) * partialDeriv i f R).re := by
  have hfun : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ Complex.reCLM (star (f x) * f x) := by
    ext x; have h := congrArg Complex.re (star_mul_self_eq_norm_sq (f x))
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h.symm
  rw [hfun, partialDeriv_clm_comp Complex.reCLM i (f := fun x ↦ star (f x) * f x) (hf.star.mul hf),
    Complex.reCLM_apply, partialDeriv_mul_complex i hf.star hf, partialDeriv_star_complex]
  have hconj : (star (partialDeriv i f R) * f R).re = (star (f R) * partialDeriv i f R).re := by
    simp [Complex.mul_re]; ring
  rw [Complex.add_re, hconj]; ring

private lemma matrixPartialDeriv_conjTranspose {d m n : ℕ} (i : Fin d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ) (R : EuclideanSpace ℝ (Fin d)) :
    matrixPartialDeriv i (fun x ↦ (A x)ᴴ) R = (matrixPartialDeriv i A R)ᴴ := by
  ext a b; simp only [matrixPartialDeriv_apply, conjTranspose_apply]
  exact partialDeriv_star_complex i

private lemma matrixPartialDeriv_mul {d m n p : ℕ} (i : Fin d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin p) ℂ} {R : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ a k, DifferentiableAt ℝ (fun x ↦ A x a k) R)
    (hB : ∀ k b, DifferentiableAt ℝ (fun x ↦ B x k b) R) :
    matrixPartialDeriv i (fun x ↦ A x * B x) R =
      matrixPartialDeriv i A R * B R + A R * matrixPartialDeriv i B R := by
  ext a b; simp only [matrixPartialDeriv_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [partialDeriv_finset_sum Finset.univ i (f := fun k x ↦ A x a k * B x k b)
    fun k _ ↦ (hA a k).mul (hB k b)]
  simp_rw [partialDeriv_mul_complex i (hA a _) (hB _ b)]; rw [Finset.sum_add_distrib]

private lemma matrixPartialDeriv_const {d m n : ℕ} (i : Fin d)
    (M : Matrix (Fin m) (Fin n) ℂ) (R : EuclideanSpace ℝ (Fin d)) :
    matrixPartialDeriv i (fun _ ↦ M) R = 0 := by
  ext a b; simp [matrixPartialDeriv_apply, partialDeriv_const]

private lemma matrixPartialDeriv_congr_nhds {d m n : ℕ} (i : Fin d)
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ} {R : EuclideanSpace ℝ (Fin d)}
    (h : A =ᶠ[𝓝 R] B) : matrixPartialDeriv i A R = matrixPartialDeriv i B R := by
  ext a b; simp only [matrixPartialDeriv_apply]
  exact partialDeriv_congr_nhds i (h.mono fun x hx ↦ congrArg (fun M ↦ M a b) hx)

private lemma contDiffAt_two_nhds {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f R) : ∀ᶠ y in 𝓝 R, ContDiffAt ℝ 2 f y := by
  obtain ⟨s, hs, hcs⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hs with ⟨v, hvs, hv_open, hRv⟩
  filter_upwards [hv_open.mem_nhds hRv] with y hy
  exact (hcs.mono hvs).contDiffAt (hv_open.mem_nhds hy)

private lemma differentiableAt_partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f R) (i : Fin d) : DifferentiableAt ℝ (partialDeriv i f) R := by
  have hf1 := (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hL : partialDeriv i f = fun y ↦ ContinuousLinearMap.apply ℝ F
      (EuclideanSpace.basisFun (Fin d) ℝ i) (fderiv ℝ f y) := by
    ext y; rw [partialDeriv_def]; rfl
  rw [hL]; exact (ContinuousLinearMap.apply ℝ F _).differentiableAt.comp R hf1

private lemma differentiableAt_unitaryGaugeField {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ}
    {R : EuclideanSpace ℝ (Fin d)}
    (hU : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) R) (i : Fin d) (a b : Fin n) :
    DifferentiableAt ℝ (fun x ↦ unitaryGaugeField U i x a b) R := by
  have h1 : ∀ c d', DifferentiableAt ℝ (fun x ↦ (U x)ᴴ c d') R := fun c d' ↦ by
    simpa [conjTranspose_apply] using ((hU d' c).differentiableAt (by simp)).star
  have h2 : ∀ c d', DifferentiableAt ℝ (fun x ↦ matrixPartialDeriv i U x c d') R := fun c d' ↦ by
    simpa [matrixPartialDeriv_apply] using differentiableAt_partialDeriv (hU c d') i
  simp only [unitaryGaugeField_def, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (h1 a k).mul (h2 k b)

private lemma partialDeriv_comm_of_contDiffAt {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f R) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) R = partialDeriv j (partialDeriv i f) R := by
  have hf1 := (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hL (k : Fin d) : partialDeriv k f = fun y ↦ ContinuousLinearMap.apply ℝ F
      (EuclideanSpace.basisFun (Fin d) ℝ k) (fderiv ℝ f y) := by
    ext y; rw [partialDeriv_def]; rfl
  rw [hL j, hL i, partialDeriv_clm_comp _ i hf1, partialDeriv_clm_comp _ j hf1]
  simp only [partialDeriv_def, ContinuousLinearMap.apply_apply]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private lemma matrixPartialDeriv_comm_of_contDiffAt {d m n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ} {R : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ A x a b) R) (i j : Fin d) :
    matrixPartialDeriv i (matrixPartialDeriv j A) R =
      matrixPartialDeriv j (matrixPartialDeriv i A) R := by
  ext a b; simp only [matrixPartialDeriv_apply]; exact partialDeriv_comm_of_contDiffAt (hA a b) i j

private lemma partialDeriv_toEuclideanLin_comp {d m n : ℕ} (i : Fin d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)} {R : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ a b, DifferentiableAt ℝ (fun x ↦ A x a b) R) (hΦ : DifferentiableAt ℝ Φ R) :
    partialDeriv i (fun x ↦ (A x).toEuclideanLin (Φ x)) R =
      (matrixPartialDeriv i A R).toEuclideanLin (Φ R) +
        (A R).toEuclideanLin (partialDeriv i Φ R) := by
  have hΦ_coord := (differentiableAt_piLp (p := 2)).mp hΦ
  have hprod_diff : DifferentiableAt ℝ (fun x ↦ (A x).toEuclideanLin (Φ x)) R := by
    rw [differentiableAt_piLp]; intro a
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun b _ ↦ (hA a b).mul (hΦ_coord b)
  ext a; rw [partialDeriv_euclideanSpace_apply i hprod_diff a]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, PiLp.add_apply,
    matrixPartialDeriv_apply]
  rw [partialDeriv_finset_sum Finset.univ i (f := fun b x ↦ A x a b * Φ x b)
    fun b _ ↦ (hA a b).mul (hΦ_coord b)]
  simp_rw [partialDeriv_mul_complex i (hA a _) (hΦ_coord _),
    ← partialDeriv_euclideanSpace_apply i hΦ]
  rw [Finset.sum_add_distrib]

private lemma norm_sub_inner_smul_sq {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) :
    ‖v - ⟪u, v⟫_ℂ • u‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) v (⟪u, v⟫_ℂ • u)
  have hre : RCLike.re ⟪v, ⟪u, v⟫_ℂ • u⟫_ℂ = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm u v]
    have hmul := congrArg Complex.re (star_mul_self_eq_norm_sq ⟪u, v⟫_ℂ)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hmul
    simpa [mul_comm] using hmul
  have hnorm_smul : ‖⟪u, v⟫_ℂ • u‖ ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by rw [norm_smul, hu, mul_one]
  rw [hre, hnorm_smul] at h; linarith

end Helpers

/-! ### Section 1: Rank-One `ketBra` and Global Projector Algebra -/

section RankOneAndProjectors

/-- Action of `|u⟩⟨v|` on a vector `w`: `(|u⟩⟨v|) w = ⟨v | w⟩ u`. -/
theorem ketBra_toEuclideanLin {n : ℕ} (u v w : EuclideanSpace ℂ (Fin n)) :
    (ketBra u v).toEuclideanLin w = ⟪v, w⟫_ℂ • u := by
  ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, ketBra_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix multiplication of rank-one operators: `|u⟩⟨v| * |w⟩⟨z| = ⟨v | w⟩ |u⟩⟨z|`. -/
theorem ketBra_mul_ketBra {n : ℕ} (u v w z : EuclideanSpace ℂ (Fin n)) :
    ketBra u v * ketBra w z = ⟪v, w⟫_ℂ • ketBra u z := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Adjoint of a rank-one operator: `(|u⟩⟨v|)† = |v⟩⟨u|`. -/
theorem ketBra_conjTranspose {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j; simp only [conjTranspose_apply, ketBra_apply, star_mul', star_star]; ring

/-- Trace of a rank-one operator: `Tr(|u⟩⟨v|) = ⟨v | u⟩`. -/
theorem trace_ketBra {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    (ketBra u v).trace = ⟪v, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, ketBra_apply, PiLp.inner_apply, RCLike.inner_apply,
    ← RCLike.star_def]

/-- Two-sided action on a rank-one matrix: `A |u⟩⟨v| B† = |A u⟩⟨B v|`. -/
theorem mul_ketBra_mul_conjTranspose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    A * ketBra u v * Bᴴ = ketBra (A.toEuclideanLin u) (B.toEuclideanLin v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, conjTranspose_apply, toEuclideanLin, toLpLin_apply,
    mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- `P⁺` is idempotent: `P⁺ P⁺ = P⁺`. -/
theorem projPlus_sq : projPlus * projPlus = projPlus := by
  rw [projPlus_def, ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K, norm_ketPlus]; simp

/-- `P⁻` is idempotent: `P⁻ P⁻ = P⁻`. -/
theorem projMinus_sq : projMinus * projMinus = projMinus := by
  rw [projMinus_def, ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K, norm_ketMinus]; simp

/-- `P⁺` is Hermitian: `(P⁺)† = P⁺`. -/
theorem projPlus_conjTranspose : projPlusᴴ = projPlus := by rw [projPlus_def, ketBra_conjTranspose]

/-- `P⁻` is Hermitian: `(P⁻)† = P⁻`. -/
theorem projMinus_conjTranspose : projMinusᴴ = projMinus := by
  rw [projMinus_def, ketBra_conjTranspose]

/-- Completeness of the global projector pair: `P⁺ + P⁻ = I`. -/
theorem projPlus_add_projMinus : projPlus + projMinus = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `P⁻ = I - P⁺`. -/
theorem projMinus_eq_one_sub_projPlus : projMinus = 1 - projPlus := by
  rw [← projPlus_add_projMinus]; abel

/-- Orthogonality: `P⁺ P⁻ = 0`. -/
theorem projPlus_mul_projMinus : projPlus * projMinus = 0 := by
  rw [projPlus_def, projMinus_def, ketBra_mul_ketBra, inner_ketPlus_ketMinus, zero_smul]

/-- Orthogonality: `P⁻ P⁺ = 0`. -/
theorem projMinus_mul_projPlus : projMinus * projPlus = 0 := by
  rw [projPlus_def, projMinus_def, ketBra_mul_ketBra, inner_ketMinus_ketPlus, zero_smul]

/-- Spin-up density matrix identity (Section 3): `P⁺ = (1 + σ₃) / 2`. -/
theorem projPlus_eq_one_add_sigma3_div_two : projPlus = (1 / 2 : ℂ) • (1 + sigma3) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

@[simp] theorem projPlus_toEuclideanLin_ketPlus : projPlus.toEuclideanLin ketPlus = ketPlus := by
  rw [projPlus_def, ketBra_toEuclideanLin, inner_self_eq_norm_sq_to_K, norm_ketPlus]; simp

@[simp] theorem projMinus_toEuclideanLin_ketPlus : projMinus.toEuclideanLin ketPlus = 0 := by
  rw [projMinus_def, ketBra_toEuclideanLin, inner_ketMinus_ketPlus, zero_smul]

@[simp] theorem projPlus_toEuclideanLin_ketMinus : projPlus.toEuclideanLin ketMinus = 0 := by
  rw [projPlus_def, ketBra_toEuclideanLin, inner_ketPlus_ketMinus, zero_smul]

@[simp] theorem projMinus_toEuclideanLin_ketMinus :
    projMinus.toEuclideanLin ketMinus = ketMinus := by
  rw [projMinus_def, ketBra_toEuclideanLin, inner_self_eq_norm_sq_to_K, norm_ketMinus]; simp

@[simp] theorem sigma3_toEuclideanLin_ketPlus : sigma3.toEuclideanLin ketPlus = ketPlus := by
  ext i; fin_cases i <;> simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]

@[simp] theorem sigma3_toEuclideanLin_ketMinus : sigma3.toEuclideanLin ketMinus = -ketMinus := by
  ext i; fin_cases i <;> simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]

/-- Any space-independent matrix linear map commutes with `partialDeriv i`. -/
theorem partialDeriv_const_matrix_toEuclideanLin {d m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin d) {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)}
    {R : EuclideanSpace ℝ (Fin d)} (hΨ : DifferentiableAt ℝ Ψ R) :
    partialDeriv i (fun x ↦ M.toEuclideanLin (Ψ x)) R = M.toEuclideanLin (partialDeriv i Ψ R) :=
  partialDeriv_clm_comp ((M.toEuclideanLin.restrictScalars ℝ).toContinuousLinearMap) i hΨ

/-- The global projector `P⁺` commutes with spatial differentiation `∇ᵢ`. -/
theorem partialDeriv_projPlus_comm {d : ℕ} (i : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (hΨ : DifferentiableAt ℝ Ψ R) :
    partialDeriv i (fun x ↦ projPlus.toEuclideanLin (Ψ x)) R =
      projPlus.toEuclideanLin (partialDeriv i Ψ R) :=
  partialDeriv_const_matrix_toEuclideanLin projPlus i hΨ

/-- The global projector `P⁻` commutes with spatial differentiation `∇ᵢ`. -/
theorem partialDeriv_projMinus_comm {d : ℕ} (i : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (hΨ : DifferentiableAt ℝ Ψ R) :
    partialDeriv i (fun x ↦ projMinus.toEuclideanLin (Ψ x)) R =
      projMinus.toEuclideanLin (partialDeriv i Ψ R) :=
  partialDeriv_const_matrix_toEuclideanLin projMinus i hΨ

end RankOneAndProjectors

/-! ### Section 2: Bloch-Pauli Correspondence and Fast Hamiltonian Spectrum -/

section BlochAndSpectrum

/-- Squared Euclidean norm of the Bloch vector: `‖blochVec u‖² = ‖u‖⁴`. -/
theorem norm_blochVec_sq (u : EuclideanSpace ℂ (Fin 2)) : ‖blochVec u‖ ^ 2 = ‖u‖ ^ 4 := by
  have hperm := blochVec_eq_blochMap_perm u
  have hnorm : ‖blochVec u‖ ^ 2 = ‖Matrix.blochMap u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three, hperm.1, hperm.2.1, hperm.2.2]; ring
  rw [hnorm, Matrix.norm_sq_blochMap]

/-- The Bloch vector of a unit spinor lies on the unit sphere `S² ⊂ ℝ³`. -/
theorem norm_blochVec_of_norm_eq_one {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖blochVec u‖ = 1 := by
  have hsq : ‖blochVec u‖ ^ 2 = 1 := by rw [norm_blochVec_sq, hu, one_pow]
  nlinarith [norm_nonneg (blochVec u)]

/-- Pure-state projector equals the Bloch density matrix: `|u⟩⟨u| = (I + n̂ · σ) / 2`. -/
theorem ketBra_self_eq_blochDensityMatrix {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ketBra u u = blochDensityMatrix (blochVec u) := by
  have hsq := norm_sq_add_norm_sq_of_norm_eq_one hu
  have hre : ∀ a : Fin 2, u a * star (u a) = ((‖u a‖ ^ 2 : ℝ) : ℂ) := fun a ↦ by
    rw [mul_comm, star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, ketBra_apply, blochDensityMatrix_apply,
      TauCeti.pauli_apply, blochVec_apply_zero, blochVec_apply_one, blochVec_apply_two,
      Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hre 0]
    conv_lhs => rw [show ‖u 0‖ ^ 2 = (1 + (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2)) / 2 by linarith]
    push_cast; ring
  · (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]); ring
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · rw [hre 1]
    conv_lhs => rw [show ‖u 1‖ ^ 2 = (1 - (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2)) / 2 by linarith]
    push_cast; ring

/-- The fast Pauli Hamiltonian `H_f(R) = -μ B(R) · σ` is Hermitian. -/
theorem isHermitian_pauliHam {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (R : EuclideanSpace ℝ (Fin d)) :
    (pauliHam μ B R).IsHermitian := by
  rw [pauliHam_def]; ext i j
  have hij := congrFun₂ (TauCeti.isHermitian_pauli (B R)) i j
  simp only [Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, star_mul']
  rw [show star ((-μ : ℝ) : ℂ) = ((-μ : ℝ) : ℂ) by simp,
    show star (TauCeti.pauli (B R) j i) = TauCeti.pauli (B R) i j by simpa using hij]

/-- The fast Pauli Hamiltonian `H_f(R) = -μ B(R) · σ` is traceless. -/
@[simp]
theorem trace_pauliHam {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (R : EuclideanSpace ℝ (Fin d)) :
    (pauliHam μ B R).trace = 0 := by
  rw [pauliHam_def, Matrix.trace_smul, TauCeti.trace_pauli, smul_zero]

/-- Square of the fast Hamiltonian: `H_f(R)² = μ² ‖B(R)‖² I`. -/
theorem pauliHam_sq {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (R : EuclideanSpace ℝ (Fin d)) :
    pauliHam μ B R * pauliHam μ B R = ((μ ^ 2 * ‖B R‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have hdot : (B R : Fin 3 → ℝ) ⬝ᵥ (B R : Fin 3 → ℝ) = ‖B R‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
  rw [pauliHam_def, Matrix.smul_mul, Matrix.mul_smul, TauCeti.pauli_mul_self, hdot, smul_smul,
    smul_smul]
  congr 1; push_cast; ring

/-- Expectation value of `n · σ` on a unit spinor `e`: `⟨e | (n · σ) | e⟩ = n · blochVec e`. -/
theorem inner_pauli_self (n : EuclideanSpace ℝ (Fin 3)) {e : EuclideanSpace ℂ (Fin 2)}
    (he : ‖e‖ = 1) :
    ⟪e, (TauCeti.pauli n).toEuclideanLin e⟫_ℂ = ((n ⬝ᵥ blochVec e : ℝ) : ℂ) := by
  have hdot : (TauCeti.pauli n * ketBra e e).trace = ⟪e, (TauCeti.pauli n).toEuclideanLin e⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply, PiLp.inner_apply,
      toEuclideanLin, toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply, ← RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hdot, ketBra_self_eq_blochDensityMatrix he, blochDensityMatrix_def, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, TauCeti.trace_pauli,
    TauCeti.trace_pauli_mul_pauli, zero_add]
  push_cast; ring

private lemma pauli_unit_eigen_iff {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {e : EuclideanSpace ℂ (Fin 2)} (he : ‖e‖ = 1) :
    (TauCeti.pauli n).toEuclideanLin e = e ↔ blochVec e = n := by
  constructor
  · intro heig
    have hinner := inner_pauli_self n he
    rw [heig, inner_self_eq_norm_sq_to_K, he, RCLike.ofReal_one, one_pow] at hinner
    have hdot : (n : Fin 3 → ℝ) ⬝ᵥ (blochVec e : Fin 3 → ℝ) = 1 := by exact_mod_cast hinner.symm
    have hnorm_b : ‖blochVec e‖ = 1 := norm_blochVec_of_norm_eq_one he
    have hsq : ‖n - blochVec e‖ ^ 2 = 0 := by
      have hsub := norm_sub_sq_real n (blochVec e)
      have hre : ⟪n, blochVec e⟫_ℝ = (n : Fin 3 → ℝ) ⬝ᵥ (blochVec e : Fin 3 → ℝ) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hre, hdot, hn, hnorm_b, one_pow] at hsub; linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  · intro hb
    have hndot : (n : Fin 3 → ℝ) ⬝ᵥ (n : Fin 3 → ℝ) = 1 := by
      have h := EuclideanSpace.norm_sq_eq n; rw [hn, one_pow] at h
      simp only [dotProduct, Real.norm_eq_abs, sq_abs] at h ⊢; simp_rw [← sq]; exact h.symm
    have hket : TauCeti.pauli n * ketBra e e = ketBra e e := by
      rw [ketBra_self_eq_blochDensityMatrix he, hb, blochDensityMatrix_def, Matrix.mul_smul,
        Matrix.mul_add, Matrix.mul_one, TauCeti.pauli_mul_self, hndot]
      simp [add_comm]
    have hlin := congrArg (fun M ↦ M.toEuclideanLin e) hket
    dsimp only at hlin
    rw [toEuclideanLin_mul_apply, ketBra_toEuclideanLin, inner_self_eq_norm_sq_to_K, he] at hlin
    simpa using hlin

private lemma pauliHam_eq_smul_unitVec {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) (hB : B R ≠ 0) :
    pauliHam μ B R = ((-μ * ‖B R‖ : ℝ) : ℂ) • TauCeti.pauli (unitVec (B R)) ∧
      pauliHam μ B R = ((μ * ‖B R‖ : ℝ) : ℂ) • TauCeti.pauli (-unitVec (B R)) := by
  have hBnorm : ‖B R‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hdecomp : B R = ‖B R‖ • unitVec (B R) := by
    rw [unitVec_def, smul_smul, mul_inv_cancel₀ hBnorm, one_smul]
  have h1 : pauliHam μ B R = ((-μ * ‖B R‖ : ℝ) : ℂ) • TauCeti.pauli (unitVec (B R)) := by
    rw [pauliHam_def]
    conv_lhs => rw [hdecomp, WithLp.ofLp_smul, TauCeti.pauli.map_smul]
    ext a b; simp [Complex.real_smul]; ring
  refine ⟨h1, ?_⟩
  rw [h1, map_neg, smul_neg]; ext a b; simp

/-- Eigenvalue `-μ ‖B R‖` characterizes alignment of the Bloch vector with `B̂(R)`. -/
theorem pauliHam_eigen_neg_iff {d : ℕ} {μ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} {e : EuclideanSpace ℂ (Fin 2)}
    (hμ : μ ≠ 0) (hB : B R ≠ 0) (he : ‖e‖ = 1) :
    (pauliHam μ B R).toEuclideanLin e = ((-μ * ‖B R‖ : ℝ) : ℂ) • e ↔
      blochVec e = unitVec (B R) := by
  have hBnorm : ‖B R‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hunit_norm : ‖unitVec (B R)‖ = 1 := by
    rw [unitVec_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hBnorm]
  have hc_ne : ((-μ * ‖B R‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hμ) hBnorm)
  rw [(pauliHam_eq_smul_unitVec μ B R hB).1, map_smul, LinearMap.smul_apply]
  exact ⟨fun heig ↦ (pauli_unit_eigen_iff hunit_norm he).mp (smul_right_injective _ hc_ne heig),
    fun hb ↦ by rw [(pauli_unit_eigen_iff hunit_norm he).mpr hb]⟩

/-- Eigenvalue `+μ ‖B R‖` characterizes anti-alignment of the Bloch vector with `B̂(R)`. -/
theorem pauliHam_eigen_pos_iff {d : ℕ} {μ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} {e : EuclideanSpace ℂ (Fin 2)}
    (hμ : μ ≠ 0) (hB : B R ≠ 0) (he : ‖e‖ = 1) :
    (pauliHam μ B R).toEuclideanLin e = ((μ * ‖B R‖ : ℝ) : ℂ) • e ↔
      blochVec e = -unitVec (B R) := by
  have hBnorm : ‖B R‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hunit_norm : ‖-unitVec (B R)‖ = 1 := by
    rw [norm_neg, unitVec_def, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hBnorm]
  have hc_ne : ((μ * ‖B R‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hμ hBnorm)
  rw [(pauliHam_eq_smul_unitVec μ B R hB).2, map_smul, LinearMap.smul_apply]
  exact ⟨fun heig ↦ (pauli_unit_eigen_iff hunit_norm he).mp (smul_right_injective _ hc_ne heig),
    fun hb ↦ by
      have h := (pauli_unit_eigen_iff hunit_norm he).mpr hb
      change (TauCeti.pauli (-(unitVec (B R)).ofLp)).toEuclideanLin e = e at h
      rw [h]⟩

/-- Density matrix of a `-μ ‖B R‖` eigenstate equals `(I + B̂(R) · σ) / 2`. -/
theorem ketBra_eq_blochDensityMatrix_of_eigen {d : ℕ} {μ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} {e : EuclideanSpace ℂ (Fin 2)}
    (hμ : μ ≠ 0) (hB : B R ≠ 0) (he : ‖e‖ = 1)
    (heig : (pauliHam μ B R).toEuclideanLin e = ((-μ * ‖B R‖ : ℝ) : ℂ) • e) :
    ketBra e e = blochDensityMatrix (unitVec (B R)) := by
  rw [ketBra_self_eq_blochDensityMatrix he, (pauliHam_eigen_neg_iff hμ hB he).mp heig]

/-- When `μ ≠ 0` and `B R ≠ 0`, `pauliHam μ B R` has distinct eigenvalues `∓ μ ‖B R‖` and
corresponding eigenstates are orthogonal. -/
theorem pauliHam_distinct_eigenvalues_and_ortho {d : ℕ} {μ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} (hμ : μ ≠ 0) (hB : B R ≠ 0) :
    -μ * ‖B R‖ ≠ μ * ‖B R‖ ∧
      ∀ e₁ e₂ : EuclideanSpace ℂ (Fin 2),
        (pauliHam μ B R).toEuclideanLin e₁ = ((-μ * ‖B R‖ : ℝ) : ℂ) • e₁ →
        (pauliHam μ B R).toEuclideanLin e₂ = ((μ * ‖B R‖ : ℝ) : ℂ) • e₂ →
        ⟪e₁, e₂⟫_ℂ = 0 := by
  have hBnorm : ‖B R‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hne : -μ * ‖B R‖ ≠ μ * ‖B R‖ := fun h ↦ by
    have h0 : (2 : ℝ) * (μ * ‖B R‖) = 0 := by linarith
    exact mul_ne_zero two_ne_zero (mul_ne_zero hμ hBnorm) h0
  refine ⟨hne, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
  have hadj : ⟪(pauliHam μ B R).toEuclideanLin e₁, e₂⟫_ℂ =
      ⟪e₁, (pauliHam μ B R).toEuclideanLin e₂⟫_ℂ := by
    rw [inner_toEuclideanLin_left, (isHermitian_pauliHam μ B R).eq]
  rw [he₁, he₂, inner_smul_left, inner_smul_right] at hadj
  have hconj : (starRingEnd ℂ) ((-μ * ‖B R‖ : ℝ) : ℂ) = ((-μ * ‖B R‖ : ℝ) : ℂ) := by simp
  rw [hconj] at hadj
  have hdiff : ((μ * ‖B R‖ : ℝ) : ℂ) - ((-μ * ‖B R‖ : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]; exact sub_ne_zero.mpr hne.symm
  exact (mul_eq_zero.mp (by linear_combination -hadj)).resolve_left hdiff

private lemma exists_norm_one_blochVec_eq (r : EuclideanSpace ℝ (Fin 3)) (hr : ‖r‖ = 1) :
    ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ blochVec u = r := by
  have hr_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq r; rw [hr, one_pow, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; linarith
  by_cases h2 : r 2 = -1
  · have hr0 : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    have hr1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
    refine ⟨!₂[0, 1], ?_, ?_⟩
    · suffices ‖(!₂[0, 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 by
        nlinarith [norm_nonneg (!₂[0, 1] : EuclideanSpace ℂ (Fin 2))]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    · ext i; fin_cases i
      · change blochVec !₂[0, 1] 0 = r 0; simp [blochVec_apply_zero, hr0]
      · change blochVec !₂[0, 1] 1 = r 1; simp [blochVec_apply_one, hr1]
      · change blochVec !₂[0, 1] 2 = r 2; simp [blochVec_apply_two, h2]
  · have hpos : 0 < 1 + r 2 := lt_of_le_of_ne
      (by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2 + 1)])
      fun h ↦ h2 (by linarith)
    set d : ℝ := Real.sqrt (2 * (1 + r 2))
    have hd_ne : d ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd_sq : d ^ 2 = 2 * (1 + r 2) := Real.sq_sqrt (by positivity)
    let u0 : ℂ := ((d / 2 : ℝ) : ℂ); let u1 : ℂ := ⟨r 0 / d, r 1 / d⟩
    have hu0_sq : ‖u0‖ ^ 2 = (1 + r 2) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hd_sq]; ring
    have hu1_sq : ‖u1‖ ^ 2 = (1 - r 2) / 2 := by
      rw [← complex_re_sq_add_im_sq u1, div_pow, div_pow, ← add_div, hd_sq,
        show r 0 ^ 2 + r 1 ^ 2 = (1 - r 2) * (1 + r 2) by linarith [hr_sq]]
      field_simp [hpos.ne']
    have hu_sq : ‖(!₂[u0, u1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖u0‖ ^ 2 + ‖u1‖ ^ 2 = 1; linarith [hu0_sq, hu1_sq]
    refine ⟨!₂[u0, u1], by nlinarith [norm_nonneg (!₂[u0, u1] : EuclideanSpace ℂ (Fin 2))], ?_⟩
    have hprod : star u0 * u1 = ⟨r 0 / 2, r 1 / 2⟩ := by
      apply Complex.ext <;> simp [u0, u1] <;> field_simp [hd_ne]
    ext i; fin_cases i
    · change blochVec !₂[u0, u1] 0 = r 0
      simp only [blochVec_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hprod]; ring
    · change blochVec !₂[u0, u1] 1 = r 1
      simp only [blochVec_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hprod]; ring
    · change blochVec !₂[u0, u1] 2 = r 2
      simp only [blochVec_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hu0_sq, hu1_sq]

/-- Existence of a local orthonormal eigenbasis `{e₊, e₋}` of `H_f(R)` when `B R ≠ 0`. -/
theorem exists_eigenbasis_pauliHam {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) (hB : B R ≠ 0) :
    ∃ ePlus eMinus : EuclideanSpace ℂ (Fin 2),
      ‖ePlus‖ = 1 ∧ ‖eMinus‖ = 1 ∧ ⟪ePlus, eMinus⟫_ℂ = 0 ∧
      (pauliHam μ B R).toEuclideanLin ePlus = ((-μ * ‖B R‖ : ℝ) : ℂ) • ePlus ∧
      (pauliHam μ B R).toEuclideanLin eMinus = ((μ * ‖B R‖ : ℝ) : ℂ) • eMinus := by
  have hBnorm : ‖B R‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hunit_norm : ‖unitVec (B R)‖ = 1 := by
    rw [unitVec_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hBnorm]
  obtain ⟨ePlus, heP_norm, heP_bloch⟩ := exists_norm_one_blochVec_eq (unitVec (B R)) hunit_norm
  let eMinus : EuclideanSpace ℂ (Fin 2) := !₂[-star (ePlus 1), star (ePlus 0)]
  have heM_norm : ‖eMinus‖ = 1 := by
    suffices ‖eMinus‖ ^ 2 = 1 by nlinarith [norm_nonneg eMinus]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖-star (ePlus 1)‖ ^ 2 + ‖star (ePlus 0)‖ ^ 2 = 1
    simp only [norm_neg, norm_star]; linarith [norm_sq_add_norm_sq_of_norm_eq_one heP_norm]
  have hortho : ⟪ePlus, eMinus⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def, eMinus,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have heM_bloch : blochVec eMinus = -unitVec (B R) := by
    rw [← heP_bloch]
    have hprod : star (eMinus 0) * eMinus 1 = -(star (ePlus 0) * ePlus 1) := by
      simp only [eMinus, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]; ring
    ext i; fin_cases i
    · change blochVec eMinus 0 = -(blochVec ePlus) 0
      rw [blochVec_apply_zero, blochVec_apply_zero, hprod, Complex.neg_re]; ring
    · change blochVec eMinus 1 = -(blochVec ePlus) 1
      rw [blochVec_apply_one, blochVec_apply_one, hprod, Complex.neg_im]; ring
    · change blochVec eMinus 2 = -(blochVec ePlus) 2
      rw [blochVec_apply_two, blochVec_apply_two]; simp [eMinus]
  refine ⟨ePlus, eMinus, heP_norm, heM_norm, hortho, ?_, ?_⟩
  · rw [(pauliHam_eq_smul_unitVec μ B R hB).1, map_smul, LinearMap.smul_apply,
      (pauli_unit_eigen_iff hunit_norm heP_norm).mpr heP_bloch]
  · have h := (pauli_unit_eigen_iff (by simpa using hunit_norm) heM_norm).mpr heM_bloch
    change (TauCeti.pauli (-(unitVec (B R)).ofLp)).toEuclideanLin eMinus = eMinus at h
    rw [(pauliHam_eq_smul_unitVec μ B R hB).2, map_smul, LinearMap.smul_apply, h]

end BlochAndSpectrum

/-! ### Section 3: Unitary Transformation and Flat `U(n)` Gauge Field -/

section UnitaryAndGauge

/-- Unitary diagonalization of the fast Hamiltonian: `U† H_f U = -μ ‖B‖ σ₃`. -/
theorem conj_pauliHam_unitary {d : ℕ} {μ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ}
    {ePlus eMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (hU : U R ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (heP : (U R).toEuclideanLin ketPlus = ePlus R)
    (heM : (U R).toEuclideanLin ketMinus = eMinus R)
    (heigP : (pauliHam μ B R).toEuclideanLin (ePlus R) = ((-μ * ‖B R‖ : ℝ) : ℂ) • ePlus R)
    (heigM : (pauliHam μ B R).toEuclideanLin (eMinus R) = ((μ * ‖B R‖ : ℝ) : ℂ) • eMinus R) :
    (U R)ᴴ * pauliHam μ B R * U R = ((-μ * ‖B R‖ : ℝ) : ℂ) • sigma3 := by
  have hU_mul : (U R)ᴴ * U R = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcol0 : ((U R)ᴴ * pauliHam μ B R * U R).toEuclideanLin ketPlus =
      (((-μ * ‖B R‖ : ℝ) : ℂ) • sigma3).toEuclideanLin ketPlus := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, heP, heigP,
      map_smul, ← heP, ← toEuclideanLin_mul_apply, hU_mul, toEuclideanLin_one_apply, map_smul,
      LinearMap.smul_apply, sigma3_toEuclideanLin_ketPlus]
  have hcol1 : ((U R)ᴴ * pauliHam μ B R * U R).toEuclideanLin ketMinus =
      (((-μ * ‖B R‖ : ℝ) : ℂ) • sigma3).toEuclideanLin ketMinus := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, heM, heigM,
      map_smul, ← heM, ← toEuclideanLin_mul_apply, hU_mul, toEuclideanLin_one_apply, map_smul,
      LinearMap.smul_apply, sigma3_toEuclideanLin_ketMinus, smul_neg, ← neg_smul]
    congr 1; push_cast; ring
  apply Matrix.toEuclideanLin.injective; apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro j; fin_cases j
  · simpa [ketPlus_def] using hcol0
  · simpa [ketMinus_def] using hcol1

/-- Skew-Hermiticity of the induced `U(n)` gauge field: `ωᵢ(R)† = -ωᵢ(R)`. -/
theorem unitaryGaugeField_skewHerm {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, (U x)ᴴ * U x = 1) :
    (unitaryGaugeField U i R)ᴴ = -unitaryGaugeField U i R := by
  have hU_star_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ (U x)ᴴ a b) R := fun a b ↦ by
    simpa [conjTranspose_apply] using (hU_diff b a).star
  have hderiv_zero : matrixPartialDeriv i (fun x ↦ (U x)ᴴ * U x) R = 0 := by
    rw [matrixPartialDeriv_congr_nhds i hU_unit, matrixPartialDeriv_const]
  rw [matrixPartialDeriv_mul i hU_star_diff hU_diff, matrixPartialDeriv_conjTranspose]
    at hderiv_zero
  have hskew : (unitaryGaugeField U i R)ᴴ + unitaryGaugeField U i R = 0 := by
    rw [unitaryGaugeField_def, conjTranspose_mul, conjTranspose_conjTranspose]; exact hderiv_zero
  exact eq_neg_of_add_eq_zero_left hskew

/-- Covariant derivative intertwines spatial differentiation with unitary frame change:
`U(R)† ∂ᵢ(U Φ)(R) = 𝒟ᵢ Φ(R)`. -/
theorem unitary_conj_partialDeriv {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_unit : U R ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ U x a b) R)
    (hΦ_diff : DifferentiableAt ℝ Φ R) :
    (U R)ᴴ.toEuclideanLin (partialDeriv i (fun x ↦ (U x).toEuclideanLin (Φ x)) R) =
      covariantDeriv (unitaryGaugeField U) i Φ R := by
  have hU_mul : (U R)ᴴ * U R = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_unit
  rw [partialDeriv_toEuclideanLin_comp i hU_diff hΦ_diff, map_add,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hU_mul, toEuclideanLin_one_apply,
    ← unitaryGaugeField_def, covariantDeriv_def, add_comm]

/-- Second covariant derivative under unitary conjugation:
`U(R)† ∂ᵢ ∂ᵢ (U Φ)(R) = 𝒟ᵢ (𝒟ᵢ Φ)(R)`. -/
theorem unitary_conj_second_partialDeriv {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_c2 : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, U x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hΦ_c2 : ContDiffAt ℝ 2 Φ R) :
    (U R)ᴴ.toEuclideanLin
        (partialDeriv i (partialDeriv i (fun x ↦ (U x).toEuclideanLin (Φ x))) R) =
      covariantDeriv (unitaryGaugeField U) i (covariantDeriv (unitaryGaugeField U) i Φ) R := by
  have hU_nhds : ∀ᶠ y in 𝓝 R, ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) y :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      contDiffAt_two_nhds (hU_c2 a b)
  have hcov_eq : ∀ᶠ y in 𝓝 R,
      partialDeriv i (fun x ↦ (U x).toEuclideanLin (Φ x)) y =
        (U y).toEuclideanLin (covariantDeriv (unitaryGaugeField U) i Φ y) := by
    filter_upwards [hU_nhds, hU_unit, contDiffAt_two_nhds hΦ_c2] with y hyU hyUnit hyΦ
    have hconj := unitary_conj_partialDeriv i hyUnit
      (fun a b ↦ (hyU a b).differentiableAt (by simp)) (hyΦ.differentiableAt (by simp))
    have hUU : U y * (U y)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hyUnit
    have happly := congrArg (fun v ↦ (U y).toEuclideanLin v) hconj
    rw [← toEuclideanLin_mul_apply, hUU, toEuclideanLin_one_apply] at happly
    exact happly
  have hcov_diff : DifferentiableAt ℝ (covariantDeriv (unitaryGaugeField U) i Φ) R := by
    have hmat_diff :
        DifferentiableAt ℝ (fun x ↦ (unitaryGaugeField U i x).toEuclideanLin (Φ x)) R := by
      rw [differentiableAt_piLp]; intro a
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun b _ ↦
        (differentiableAt_unitaryGaugeField hU_c2 i a b).mul
          ((differentiableAt_piLp (p := 2)).mp (hΦ_c2.differentiableAt (by simp)) b)
    have hcov_fun : covariantDeriv (unitaryGaugeField U) i Φ =
        fun x ↦ partialDeriv i Φ x + (unitaryGaugeField U i x).toEuclideanLin (Φ x) := by
      ext x; rw [covariantDeriv_def]
    rw [hcov_fun]; exact (differentiableAt_partialDeriv hΦ_c2 i).add hmat_diff
  rw [partialDeriv_congr_nhds i hcov_eq]
  exact unitary_conj_partialDeriv i hU_unit.self_of_nhds
    (fun a b ↦ (hU_c2 a b).differentiableAt (by simp)) hcov_diff

/-- Transformed total Hamiltonian (eqs. `neweigenvalue`, `hprimeexpression`):
`U† H_T (U Φ) = -μ ‖B‖ σ₃ Φ - c ∑ᵢ 𝒟ᵢ 𝒟ᵢ Φ`. -/
theorem transformed_totalHam_eq {d : ℕ} (μ coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ)
    (ePlus eMinus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (R : EuclideanSpace ℝ (Fin d))
    (hU_c2 : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hΦ_c2 : ContDiffAt ℝ 2 Φ R)
    (heP : (U R).toEuclideanLin ketPlus = ePlus R)
    (heM : (U R).toEuclideanLin ketMinus = eMinus R)
    (heigP : (pauliHam μ B R).toEuclideanLin (ePlus R) = ((-μ * ‖B R‖ : ℝ) : ℂ) • ePlus R)
    (heigM : (pauliHam μ B R).toEuclideanLin (eMinus R) = ((μ * ‖B R‖ : ℝ) : ℂ) • eMinus R) :
    (U R)ᴴ.toEuclideanLin
        ((pauliHam μ B R).toEuclideanLin ((U R).toEuclideanLin (Φ R)) -
          (coeff : ℂ) • ∑ i : Fin d,
            partialDeriv i (partialDeriv i (fun x ↦ (U x).toEuclideanLin (Φ x))) R) =
      (((-μ * ‖B R‖ : ℝ) : ℂ) • sigma3).toEuclideanLin (Φ R) -
        (coeff : ℂ) • ∑ i : Fin d,
          covariantDeriv (unitaryGaugeField U) i (covariantDeriv (unitaryGaugeField U) i Φ) R := by
  have hconj := conj_pauliHam_unitary hU_unit.self_of_nhds heP heM heigP heigM
  rw [map_sub, map_smul, map_sum, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hconj]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ unitary_conj_second_partialDeriv i hU_c2 hU_unit hΦ_c2

/-- Maurer-Cartan flatness of the induced `U(n)` gauge connection:
`∂ᵢ ωⱼ - ∂ⱼ ωᵢ + ωᵢ ωⱼ - ωⱼ ωᵢ = 0`. -/
theorem unitaryGaugeField_flat {d n : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (i j : Fin d)
    (hU_c2 : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, U x ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    matrixPartialDeriv i (unitaryGaugeField U j) R -
        matrixPartialDeriv j (unitaryGaugeField U i) R +
        unitaryGaugeField U i R * unitaryGaugeField U j R -
        unitaryGaugeField U j R * unitaryGaugeField U i R = 0 := by
  have hU_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ U x a b) R :=
    fun a b ↦ (hU_c2 a b).differentiableAt (by simp)
  have hU_star_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ (U x)ᴴ a b) R :=
    fun a b ↦ (hU_diff b a).star
  have hUd_diff : ∀ k a b, DifferentiableAt ℝ (fun x ↦ matrixPartialDeriv k U x a b) R :=
    fun k a b ↦ by
      simpa [matrixPartialDeriv_apply] using differentiableAt_partialDeriv (hU_c2 a b) k
  have hU_mul_R : U R * (U R)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_unit.self_of_nhds
  have hunit_mul : ∀ᶠ x in 𝓝 R, (U x)ᴴ * U x = 1 :=
    hU_unit.mono fun x hx ↦ by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hx
  have hskew (k : Fin d) :
      matrixPartialDeriv k (fun x ↦ (U x)ᴴ) R = -unitaryGaugeField U k R * (U R)ᴴ := by
    have h0 : matrixPartialDeriv k (fun x ↦ (U x)ᴴ * U x) R = 0 := by
      rw [matrixPartialDeriv_congr_nhds k hunit_mul, matrixPartialDeriv_const]
    rw [matrixPartialDeriv_mul k hU_star_diff hU_diff] at h0
    have hmul : matrixPartialDeriv k (fun x ↦ (U x)ᴴ) R * U R = -unitaryGaugeField U k R := by
      rw [unitaryGaugeField_def]; exact eq_neg_of_add_eq_zero_left h0
    calc matrixPartialDeriv k (fun x ↦ (U x)ᴴ) R
        = matrixPartialDeriv k (fun x ↦ (U x)ᴴ) R * (U R * (U R)ᴴ) := by
            rw [hU_mul_R, Matrix.mul_one]
      _ = (matrixPartialDeriv k (fun x ↦ (U x)ᴴ) R * U R) * (U R)ᴴ := by rw [Matrix.mul_assoc]
      _ = -unitaryGaugeField U k R * (U R)ᴴ := by rw [hmul]
  have hderiv_ω (k l : Fin d) :
      matrixPartialDeriv k (unitaryGaugeField U l) R =
        -unitaryGaugeField U k R * unitaryGaugeField U l R +
          (U R)ᴴ * matrixPartialDeriv k (matrixPartialDeriv l U) R := by
    have hω_fun : unitaryGaugeField U l = fun x ↦ (U x)ᴴ * matrixPartialDeriv l U x := by
      ext x a b; rw [unitaryGaugeField_def]
    rw [hω_fun, matrixPartialDeriv_mul k hU_star_diff (hUd_diff l)]
    dsimp only
    rw [hskew k, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, ← unitaryGaugeField_def,
      ← Matrix.neg_mul]
  rw [hderiv_ω i j, hderiv_ω j i, matrixPartialDeriv_comm_of_contDiffAt hU_c2 i j]
  simp only [Matrix.neg_mul]; abel

end UnitaryAndGauge

/-! ### Section 4: Reduced Hamiltonian, Berry Connection, and Geometric Scalar Potential -/

section ReducedHamiltonianAndVGeom

/-- Berry connection equals the `(+,+)` matrix element of the `U(2)` gauge field:
`Aᵢ(R) = ⟨e₊(R) | ∂ᵢ e₊(R)⟩ = ⟨+ | ωᵢ(R) | +⟩`. -/
theorem berryConnection_eq_gauge_entry {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ}
    {ePlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ U x a b) R)
    (he : ∀ᶠ x in 𝓝 R, ePlus x = (U x).toEuclideanLin ketPlus) :
    berryConnection ePlus i R = ⟪ketPlus, (unitaryGaugeField U i R).toEuclideanLin ketPlus⟫_ℂ := by
  have hconst_diff : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ ketPlus) R :=
    differentiableAt_const _
  rw [berryConnection_def, he.self_of_nhds, partialDeriv_congr_nhds i he,
    partialDeriv_toEuclideanLin_comp i hU_diff hconst_diff, partialDeriv_const, map_zero, add_zero,
    inner_toEuclideanLin_right, ← toEuclideanLin_mul_apply, ← unitaryGaugeField_def]

/-- Normalization implies the Berry connection is purely imaginary: `Re Aᵢ(R) = 0`. -/
theorem berryConnection_re_eq_zero {d n : ℕ}
    {e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (he_diff : DifferentiableAt ℝ e R) (he_norm : ∀ᶠ x in 𝓝 R, ‖e x‖ = 1) :
    (berryConnection e i R).re = 0 := by
  have he_coord : ∀ a, DifferentiableAt ℝ (fun x ↦ e x a) R :=
    (differentiableAt_piLp (p := 2)).mp he_diff
  have hsq_eq : (fun x ↦ ‖e x‖ ^ 2) =ᶠ[𝓝 R] (fun _ ↦ (1 : ℝ)) :=
    he_norm.mono fun x hx ↦ by dsimp only; rw [hx, one_pow]
  have hderiv_zero : partialDeriv i (fun x ↦ ‖e x‖ ^ 2) R = 0 := by
    rw [partialDeriv_congr_nhds i hsq_eq, partialDeriv_const]
  have hsum_eq : (fun x ↦ ‖e x‖ ^ 2) = fun x ↦ ∑ a : Fin n, ‖e x a‖ ^ 2 := by
    ext x; exact EuclideanSpace.norm_sq_eq (e x)
  rw [hsum_eq, partialDeriv_finset_sum Finset.univ i (f := fun a x ↦ ‖e x a‖ ^ 2)
    fun a _ ↦ (he_coord a).norm_sq ℂ] at hderiv_zero
  simp_rw [partialDeriv_norm_sq_complex i (he_coord _),
    ← partialDeriv_euclideanSpace_apply i he_diff _, ← Finset.mul_sum] at hderiv_zero
  have hinner_re : (berryConnection e i R).re =
      ∑ a : Fin n, (star (e R a) * partialDeriv i e R a).re := by
    simp only [berryConnection_def, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]
  rw [hinner_re]; linarith

/-- Projector splitting of the squared covariant derivative (eq. `identity`):
`⟨+ | 𝒟ᵢ 𝒟ᵢ (ξ |+⟩)⟩ = (∂ᵢ + Aᵢ)(∂ᵢ + Aᵢ) ξ + ⟨+ | ωᵢ P⁻ ωᵢ | +⟩ ξ`. -/
theorem covariantDeriv_projPlus_split {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ}
    {ePlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {ξ : EuclideanSpace ℝ (Fin d) → ℂ} {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_c2 : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) R) (hξ_c2 : ContDiffAt ℝ 2 ξ R)
    (he : ∀ᶠ x in 𝓝 R, ePlus x = (U x).toEuclideanLin ketPlus) :
    ⟪ketPlus,
        covariantDeriv (unitaryGaugeField U) i
          (covariantDeriv (unitaryGaugeField U) i (fun x ↦ ξ x • ketPlus)) R⟫_ℂ =
      (partialDeriv i (fun y ↦ partialDeriv i ξ y + berryConnection ePlus i y * ξ y) R +
        berryConnection ePlus i R * (partialDeriv i ξ R + berryConnection ePlus i R * ξ R)) +
      ⟪ketPlus, (unitaryGaugeField U i R * projMinus * unitaryGaugeField U i R).toEuclideanLin
        ketPlus⟫_ℂ * ξ R := by
  let ω := unitaryGaugeField U
  let A := berryConnection ePlus
  have hU_nhds : ∀ᶠ y in 𝓝 R, ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) y :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      contDiffAt_two_nhds (hU_c2 a b)
  have he_nhds : ∀ᶠ y in 𝓝 R, ∀ᶠ x in 𝓝 y, ePlus x = (U x).toEuclideanLin ketPlus :=
    eventually_eventually_nhds.mpr he
  have hsplit_nhds : ∀ᶠ y in 𝓝 R,
      covariantDeriv ω i (fun x ↦ ξ x • ketPlus) y =
        (partialDeriv i ξ y + A i y * ξ y) • ketPlus +
          ξ y • projMinus.toEuclideanLin ((ω i y).toEuclideanLin ketPlus) := by
    filter_upwards [hU_nhds, contDiffAt_two_nhds hξ_c2, he_nhds] with y hyU hyξ hy_e
    have hA_y : A i y = ⟪ketPlus, (ω i y).toEuclideanLin ketPlus⟫_ℂ :=
      berryConnection_eq_gauge_entry i (fun a b ↦ (hyU a b).differentiableAt (by simp)) hy_e
    have hΦ_deriv : partialDeriv i (fun x ↦ ξ x • ketPlus) y = partialDeriv i ξ y • ketPlus := by
      rw [partialDeriv_smul_complex i (hyξ.differentiableAt (by simp)) (differentiableAt_const _),
        partialDeriv_const, smul_zero, add_zero]
    have hω_split : (ω i y).toEuclideanLin ketPlus =
        A i y • ketPlus + projMinus.toEuclideanLin ((ω i y).toEuclideanLin ketPlus) := by
      have h1 := congrArg (fun M ↦ M.toEuclideanLin ((ω i y).toEuclideanLin ketPlus))
        projPlus_add_projMinus
      rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, projPlus_def,
        ketBra_toEuclideanLin, ← hA_y] at h1
      exact h1.symm
    conv_lhs => rw [covariantDeriv_def, hΦ_deriv, map_smul, hω_split]
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, mul_comm (ξ y)]
  have hω_diff := differentiableAt_unitaryGaugeField hU_c2 i
  have hA_diff : DifferentiableAt ℝ (A i) R := by
    have heq : A i =ᶠ[𝓝 R] fun y ↦ ⟪ketPlus, (ω i y).toEuclideanLin ketPlus⟫_ℂ := by
      filter_upwards [hU_nhds, he_nhds] with y hyU hy_e
      exact berryConnection_eq_gauge_entry i (fun a b ↦ (hyU a b).differentiableAt (by simp)) hy_e
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      RCLike.inner_apply, ← RCLike.star_def]
    exact DifferentiableAt.fun_sum fun a _ ↦
      DifferentiableAt.mul (DifferentiableAt.fun_sum fun b _ ↦
        (hω_diff a b).mul (differentiableAt_const (ketPlus b)))
        (differentiableAt_const (star (ketPlus a)))
  have hξ_diff : DifferentiableAt ℝ ξ R := hξ_c2.differentiableAt (by simp)
  have hη_diff : DifferentiableAt ℝ (fun y ↦ partialDeriv i ξ y + A i y * ξ y) R :=
    (differentiableAt_partialDeriv hξ_c2 i).add (hA_diff.mul hξ_diff)
  have hψ_diff :
      DifferentiableAt ℝ (fun y ↦ ξ y • projMinus.toEuclideanLin ((ω i y).toEuclideanLin ketPlus))
        R := by
    rw [differentiableAt_piLp]; intro a
    simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    exact hξ_diff.mul (DifferentiableAt.fun_sum fun b _ ↦
      (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun c _ ↦
        (hω_diff b c).mul (differentiableAt_const (ketPlus c))))
  have hterm1_diff : DifferentiableAt ℝ (fun y ↦ (partialDeriv i ξ y + A i y * ξ y) • ketPlus) R :=
    hη_diff.smul (differentiableAt_const _)
  have hderiv_orth : ⟪ketPlus,
      partialDeriv i (fun y ↦ ξ y • projMinus.toEuclideanLin ((ω i y).toEuclideanLin ketPlus))
        R⟫_ℂ = 0 := by
    let L : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
      ((innerₛₗ ℂ ketPlus).restrictScalars ℝ).toContinuousLinearMap
    have hL := partialDeriv_clm_comp L i hψ_diff
    have h0 : (fun y ↦ L (ξ y • projMinus.toEuclideanLin ((ω i y).toEuclideanLin ketPlus))) =
        fun _ ↦ (0 : ℂ) := by
      ext y
      change ⟪ketPlus, ξ y • projMinus.toEuclideanLin ((ω i y).toEuclideanLin ketPlus)⟫_ℂ = 0
      rw [inner_smul_right, inner_toEuclideanLin_left, projMinus_conjTranspose,
        projMinus_toEuclideanLin_ketPlus, inner_zero_left, mul_zero]
    rw [h0, partialDeriv_const] at hL; exact hL.symm
  have hA_R : A i R = ⟪ketPlus, (ω i R).toEuclideanLin ketPlus⟫_ℂ :=
    berryConnection_eq_gauge_entry i (fun a b ↦ (hU_c2 a b).differentiableAt (by simp)) he
  rw [covariantDeriv_def, partialDeriv_congr_nhds i hsplit_nhds, hsplit_nhds.self_of_nhds,
    partialDeriv_add i hterm1_diff hψ_diff,
    partialDeriv_smul_complex i hη_diff (differentiableAt_const _), partialDeriv_const,
    smul_zero, add_zero, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
    inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_ketPlus, RCLike.ofReal_one, one_pow, mul_one, hderiv_orth,
    add_zero, ← hA_R]
  dsimp only [ω]
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  ring

/-- Orthogonal-projector form of eq. `(final)`:
`⟨+ | ωᵢ P⁻ ωᵢ | +⟩ = -⟨∂ᵢ e₊ | (I - |e₊⟩⟨e₊|) | ∂ᵢ e₊⟩`. -/
theorem gauge_projMinus_gauge_eq_ortho_proj {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ}
    {ePlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (he : ∀ᶠ x in 𝓝 R, ePlus x = (U x).toEuclideanLin ketPlus) :
    ⟪ketPlus,
        (unitaryGaugeField U i R * projMinus * unitaryGaugeField U i R).toEuclideanLin
          ketPlus⟫_ℂ =
      -⟪partialDeriv i ePlus R,
          (1 - ketBra (ePlus R) (ePlus R)).toEuclideanLin (partialDeriv i ePlus R)⟫_ℂ := by
  have hunit_mul : ∀ᶠ x in 𝓝 R, (U x)ᴴ * U x = 1 :=
    hU_unit.mono fun x hx ↦ by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hx
  have hskew := unitaryGaugeField_skewHerm i hU_diff hunit_mul
  have hUU : U R * (U R)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_unit.self_of_nhds
  have hproj_conj : U R * projMinus * (U R)ᴴ = 1 - ketBra (ePlus R) (ePlus R) := by
    rw [projMinus_eq_one_sub_projPlus, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU,
      projPlus_def, mul_ketBra_mul_conjTranspose, he.self_of_nhds]
  have hω_ket : (unitaryGaugeField U i R).toEuclideanLin ketPlus =
      (U R)ᴴ.toEuclideanLin (partialDeriv i ePlus R) := by
    rw [partialDeriv_congr_nhds i he, partialDeriv_toEuclideanLin_comp i hU_diff
      (differentiableAt_const _), partialDeriv_const, map_zero, add_zero, unitaryGaugeField_def,
      toEuclideanLin_mul_apply]
  rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, inner_toEuclideanLin_left, hskew, map_neg,
    LinearMap.neg_apply, inner_neg_left, toEuclideanLin_mul_apply, hω_ket,
    inner_toEuclideanLin_right ((U R)ᴴ), conjTranspose_conjTranspose,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hproj_conj]

/-- Geometric potential term in the projector splitting (eqs. `expansion`–`final`):
`⟨+ | ωᵢ P⁻ ωᵢ | +⟩ = -(‖∂ᵢ e₊‖² - ‖⟨e₊ | ∂ᵢ e₊⟩‖²)`. -/
theorem gauge_projMinus_gauge_eq_geom {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ}
    {ePlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hU_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (he : ∀ᶠ x in 𝓝 R, ePlus x = (U x).toEuclideanLin ketPlus) :
    ⟪ketPlus,
        (unitaryGaugeField U i R * projMinus * unitaryGaugeField U i R).toEuclideanLin
          ketPlus⟫_ℂ =
      -((‖partialDeriv i ePlus R‖ ^ 2 - ‖⟪ePlus R, partialDeriv i ePlus R⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [gauge_projMinus_gauge_eq_ortho_proj i hU_diff hU_unit he, map_sub, LinearMap.sub_apply,
    inner_sub_right, toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, ketBra_toEuclideanLin,
    inner_smul_right, ← inner_conj_symm (partialDeriv i ePlus R) (ePlus R)]
  have hmul : ⟪ePlus R, partialDeriv i ePlus R⟫_ℂ *
        (starRingEnd ℂ) ⟪ePlus R, partialDeriv i ePlus R⟫_ℂ =
      (‖⟪ePlus R, partialDeriv i ePlus R⟫_ℂ‖ : ℂ) ^ 2 := by
    rw [mul_comm, ← Complex.star_def, star_mul_self_eq_norm_sq]
  rw [hmul]; push_cast; rfl

/-- Full reduced-Hamiltonian identity (eqs. `hreduced`–`geometricscalarpotential`):
`⟨+ | U† H_T (U (ξ |+⟩))⟩ = V_dyn ξ - c ∑ᵢ (∇ᵢ + Aᵢ)(∇ᵢ + Aᵢ) ξ + V_geom ξ`. -/
theorem reduced_hamiltonian_identity {d : ℕ} (μ coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin d) → Matrix (Fin 2) (Fin 2) ℂ)
    (ePlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2))
    (ξ : EuclideanSpace ℝ (Fin d) → ℂ) (R : EuclideanSpace ℝ (Fin d))
    (hU_c2 : ∀ a b, ContDiffAt ℝ 2 (fun x ↦ U x a b) R)
    (hU_unit : ∀ᶠ x in 𝓝 R, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hξ_c2 : ContDiffAt ℝ 2 ξ R)
    (he : ∀ᶠ x in 𝓝 R, ePlus x = (U x).toEuclideanLin ketPlus)
    (heig : (pauliHam μ B R).toEuclideanLin (ePlus R) = ((-μ * ‖B R‖ : ℝ) : ℂ) • ePlus R) :
    ⟪ketPlus,
        (U R)ᴴ.toEuclideanLin
          ((pauliHam μ B R).toEuclideanLin ((U R).toEuclideanLin (ξ R • ketPlus)) -
            (coeff : ℂ) • ∑ i : Fin d,
              partialDeriv i (partialDeriv i (fun x ↦ (U x).toEuclideanLin (ξ x • ketPlus))) R)⟫_ℂ =
      (dynPotential μ B R : ℂ) * ξ R -
        (coeff : ℂ) * ∑ i : Fin d,
          (partialDeriv i (fun y ↦ partialDeriv i ξ y + berryConnection ePlus i y * ξ y) R +
            berryConnection ePlus i R *
              (partialDeriv i ξ R + berryConnection ePlus i R * ξ R)) +
        (geomScalarPotential coeff ePlus R : ℂ) * ξ R := by
  have hU_mul : (U R)ᴴ * U R = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_unit.self_of_nhds
  have hΦ_c2 : ContDiffAt ℝ 2 (fun x ↦ ξ x • ketPlus) R := hξ_c2.smul contDiffAt_const
  have hdyn : ⟪ketPlus,
      (U R)ᴴ.toEuclideanLin
        ((pauliHam μ B R).toEuclideanLin ((U R).toEuclideanLin (ξ R • ketPlus)))⟫_ℂ =
      (dynPotential μ B R : ℂ) * ξ R := by
    rw [map_smul, ← he.self_of_nhds, map_smul, heig, smul_comm, map_smul, map_smul,
      he.self_of_nhds, ← toEuclideanLin_mul_apply, hU_mul, toEuclideanLin_one_apply]
    simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_ketPlus, RCLike.ofReal_one,
      one_pow, mul_one, dynPotential_def]
  have hkin : ⟪ketPlus,
      (U R)ᴴ.toEuclideanLin
        ((coeff : ℂ) • ∑ i : Fin d,
          partialDeriv i (partialDeriv i (fun x ↦ (U x).toEuclideanLin (ξ x • ketPlus))) R)⟫_ℂ =
      (coeff : ℂ) * ∑ i : Fin d,
        (partialDeriv i (fun y ↦ partialDeriv i ξ y + berryConnection ePlus i y * ξ y) R +
          berryConnection ePlus i R * (partialDeriv i ξ R + berryConnection ePlus i R * ξ R)) -
        (geomScalarPotential coeff ePlus R : ℂ) * ξ R := by
    rw [map_smul, map_sum, inner_smul_right, inner_sum]
    have hsum : ∑ i : Fin d, ⟪ketPlus, (U R)ᴴ.toEuclideanLin
        (partialDeriv i (partialDeriv i (fun x ↦ (U x).toEuclideanLin (ξ x • ketPlus))) R)⟫_ℂ =
        (∑ i : Fin d, (partialDeriv i (fun y ↦ partialDeriv i ξ y + berryConnection ePlus i y * ξ y)
            R + berryConnection ePlus i R *
              (partialDeriv i ξ R + berryConnection ePlus i R * ξ R))) -
          (∑ i : Fin d,
            ((‖partialDeriv i ePlus R‖ ^ 2 -
                ‖⟪ePlus R, partialDeriv i ePlus R⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) * ξ R := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [unitary_conj_second_partialDeriv i hU_c2 hU_unit hΦ_c2,
        covariantDeriv_projPlus_split i hU_c2 hξ_c2 he,
        gauge_projMinus_gauge_eq_geom i (fun a b ↦ (hU_c2 a b).differentiableAt (by simp))
          hU_unit he]
      ring
    rw [hsum, geomScalarPotential_def]; push_cast; ring
  rw [map_sub, inner_sub_right, hdyn, hkin]; ring

/-- Non-negativity of the geometric scalar potential: `V_geom ≥ 0` when `coeff ≥ 0` and
`‖e(R)‖ = 1`. -/
theorem geomScalarPotential_nonneg {d n : ℕ} {coeff : ℝ}
    {e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)}
    {R : EuclideanSpace ℝ (Fin d)} (hcoeff : 0 ≤ coeff) (he : ‖e R‖ = 1) :
    0 ≤ geomScalarPotential coeff e R := by
  rw [geomScalarPotential_def]; refine mul_nonneg hcoeff (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [← norm_sub_inner_smul_sq he]; exact sq_nonneg _

/-- Vanishing characterization of the geometric scalar potential: for `coeff > 0` and `‖e(R)‖ = 1`,
`V_geom(R) = 0` iff every spatial derivative `∂ᵢ e(R)` is collinear with `e(R)`. -/
theorem geomScalarPotential_eq_zero_iff_collinear {d n : ℕ} {coeff : ℝ}
    {e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n)}
    {R : EuclideanSpace ℝ (Fin d)} (hcoeff : 0 < coeff) (he : ‖e R‖ = 1) :
    geomScalarPotential coeff e R = 0 ↔ ∀ i : Fin d, ∃ c : ℂ, partialDeriv i e R = c • e R := by
  rw [geomScalarPotential_def, mul_eq_zero, or_iff_right hcoeff.ne']
  have hterm : ∀ i : Fin d,
      ‖partialDeriv i e R‖ ^ 2 - ‖⟪e R, partialDeriv i e R⟫_ℂ‖ ^ 2 =
        ‖partialDeriv i e R - ⟪e R, partialDeriv i e R⟫_ℂ • e R‖ ^ 2 := fun i ↦
    (norm_sub_inner_smul_sq he).symm
  simp_rw [hterm]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i
    have h0 : ‖partialDeriv i e R - ⟪e R, partialDeriv i e R⟫_ℂ • e R‖ = 0 :=
      sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    exact ⟨⟪e R, partialDeriv i e R⟫_ℂ, sub_eq_zero.mp (norm_eq_zero.mp h0)⟩
  · intro h i _
    rcases h i with ⟨c, hc⟩
    have hc_inner : ⟪e R, partialDeriv i e R⟫_ℂ = c := by
      rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, he, RCLike.ofReal_one, one_pow, mul_one]
    rw [hc_inner, hc, sub_self, norm_zero, zero_pow two_ne_zero]

private lemma norm_sub_inner_sq_eq_quarter_norm_bloch_deriv {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : ‖u‖ = 1) (huv : (star (u 0) * v 0 + star (u 1) * v 1).re = 0) :
    ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 =
      (1 / 4 : ℝ) *
        ((2 * (star (v 0) * u 1 + star (u 0) * v 1).re) ^ 2 +
         (2 * (star (v 0) * u 1 + star (u 0) * v 1).im) ^ 2 +
         (2 * (star (u 0) * v 0).re - 2 * (star (u 1) * v 1).re) ^ 2) := by
  have hu_sq : (u 0).re ^ 2 + (u 0).im ^ 2 + ((u 1).re ^ 2 + (u 1).im ^ 2) = 1 := by
    have h := norm_sq_add_norm_sq_of_norm_eq_one hu
    rwa [← complex_re_sq_add_im_sq (u 0), ← complex_re_sq_add_im_sq (u 1)] at h
  have hv_sq : ‖v‖ ^ 2 = (v 0).re ^ 2 + (v 0).im ^ 2 + ((v 1).re ^ 2 + (v 1).im ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← complex_re_sq_add_im_sq (v 0),
      ← complex_re_sq_add_im_sq (v 1)]
  have hinner : ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def]; ring
  rw [hinner, ← complex_re_sq_add_im_sq, huv, hv_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  linear_combination -((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2) * hu_sq

/-- Bloch-sphere formula for the geometric scalar potential:
`V_geom(R) = (c / 4) ∑ᵢ ‖∂ᵢ B̂(R)‖²` when `e₊` has Bloch vector `B̂` near `R`. -/
theorem geomScalarPotential_eq_bloch {d : ℕ} (coeff : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {ePlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin 2)}
    {R : EuclideanSpace ℝ (Fin d)} (he_diff : DifferentiableAt ℝ ePlus R)
    (he_norm : ∀ᶠ x in 𝓝 R, ‖ePlus x‖ = 1)
    (hbloch : ∀ᶠ x in 𝓝 R, blochVec (ePlus x) = unitVec (B x)) :
    geomScalarPotential coeff ePlus R = geomScalarPotentialBloch coeff B R := by
  rw [geomScalarPotential_def, geomScalarPotentialBloch_def, div_eq_mul_inv, mul_assoc]
  congr 1; rw [← one_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_coord : ∀ a : Fin 2, DifferentiableAt ℝ (fun x ↦ ePlus x a) R :=
    (differentiableAt_piLp (p := 2)).mp he_diff
  have huv : (star (ePlus R 0) * partialDeriv i ePlus R 0 +
      star (ePlus R 1) * partialDeriv i ePlus R 1).re = 0 := by
    have h0 := berryConnection_re_eq_zero i he_diff he_norm
    simp only [berryConnection_def, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      ← RCLike.star_def] at h0
    rwa [mul_comm (partialDeriv i ePlus R 0), mul_comm (partialDeriv i ePlus R 1)] at h0
  have hprod_diff : DifferentiableAt ℝ (fun x ↦ star (ePlus x 0) * ePlus x 1) R :=
    (he_coord 0).star.mul (he_coord 1)
  have hbloch_diff : DifferentiableAt ℝ (fun x ↦ blochVec (ePlus x)) R := by
    rw [differentiableAt_piLp]; intro k; fin_cases k
    · simpa [blochVec_apply_zero] using
        (Complex.reCLM.differentiableAt.comp R hprod_diff).const_mul 2
    · simpa [blochVec_apply_one] using
        (Complex.imCLM.differentiableAt.comp R hprod_diff).const_mul 2
    · simpa [blochVec_apply_two] using ((he_coord 0).norm_sq ℂ).fun_sub ((he_coord 1).norm_sq ℂ)
  have hbloch_deriv : partialDeriv i (fun x ↦ unitVec (B x)) R =
      partialDeriv i (fun x ↦ blochVec (ePlus x)) R := (partialDeriv_congr_nhds i hbloch).symm
  have hd_prod : partialDeriv i (fun x ↦ star (ePlus x 0) * ePlus x 1) R =
      star (partialDeriv i ePlus R 0) * ePlus R 1 +
        star (ePlus R 0) * partialDeriv i ePlus R 1 := by
    rw [partialDeriv_mul_complex i (he_coord 0).star (he_coord 1), partialDeriv_star_complex,
      ← partialDeriv_euclideanSpace_apply i he_diff 0,
      ← partialDeriv_euclideanSpace_apply i he_diff 1]
  have hd0 : partialDeriv i (fun x ↦ blochVec (ePlus x)) R 0 =
      2 * (star (partialDeriv i ePlus R 0) * ePlus R 1 +
        star (ePlus R 0) * partialDeriv i ePlus R 1).re := by
    rw [partialDeriv_euclideanSpace_apply i hbloch_diff 0]; simp only [blochVec_apply_zero]
    rw [← hd_prod]
    simpa [smul_apply, smul_eq_mul] using
      partialDeriv_clm_comp ((2 : ℝ) • Complex.reCLM) i hprod_diff
  have hd1 : partialDeriv i (fun x ↦ blochVec (ePlus x)) R 1 =
      2 * (star (partialDeriv i ePlus R 0) * ePlus R 1 +
        star (ePlus R 0) * partialDeriv i ePlus R 1).im := by
    rw [partialDeriv_euclideanSpace_apply i hbloch_diff 1]; simp only [blochVec_apply_one]
    rw [← hd_prod]
    simpa [smul_apply, smul_eq_mul] using
      partialDeriv_clm_comp ((2 : ℝ) • Complex.imCLM) i hprod_diff
  have hd2 : partialDeriv i (fun x ↦ blochVec (ePlus x)) R 2 =
      2 * (star (ePlus R 0) * partialDeriv i ePlus R 0).re -
        2 * (star (ePlus R 1) * partialDeriv i ePlus R 1).re := by
    rw [partialDeriv_euclideanSpace_apply i hbloch_diff 2]; simp only [blochVec_apply_two]
    rw [partialDeriv_sub i ((he_coord 0).norm_sq ℂ) ((he_coord 1).norm_sq ℂ),
      partialDeriv_norm_sq_complex i (he_coord 0),
      partialDeriv_norm_sq_complex i (he_coord 1),
      ← partialDeriv_euclideanSpace_apply i he_diff 0,
      ← partialDeriv_euclideanSpace_apply i he_diff 1]
  rw [hbloch_deriv]
  conv_rhs =>
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hd0, hd1, hd2]
  exact norm_sub_inner_sq_eq_quarter_norm_bloch_deriv he_norm.self_of_nhds huv

private lemma differentiableOn_unitVec_comp {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hB_diff : DifferentiableOn ℝ B Ω) (hB_ne : ∀ R ∈ Ω, B R ≠ 0) :
    DifferentiableOn ℝ (fun x ↦ unitVec (B x)) Ω := by
  intro R hR
  have hBR : DifferentiableWithinAt ℝ B Ω R := hB_diff R hR
  have hnorm : DifferentiableWithinAt ℝ (fun x ↦ ‖B x‖) Ω R := hBR.norm ℝ (hB_ne R hR)
  have hinv : DifferentiableWithinAt ℝ (fun x ↦ ‖B x‖⁻¹) Ω R :=
    hnorm.inv (norm_ne_zero_iff.mpr (hB_ne R hR))
  have hfun : (fun x ↦ unitVec (B x)) = fun x ↦ ‖B x‖⁻¹ • B x := by ext x i; rw [unitVec_def]
  rw [hfun]; exact DifferentiableWithinAt.smul hinv hBR

/-- On a connected open set `Ω` where `B` is differentiable and non-vanishing, `V_geom = 0` on
`Ω` (for `coeff > 0`) if and only if the direction `B̂(R) = unitVec (B R)` is constant on `Ω`. -/
theorem geomScalarPotentialBloch_eq_zero_on_connected_iff {d : ℕ} {coeff : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hB_diff : DifferentiableOn ℝ B Ω) (hB_ne : ∀ R ∈ Ω, B R ≠ 0) (hcoeff : 0 < coeff) :
    (∀ R ∈ Ω, geomScalarPotentialBloch coeff B R = 0) ↔
      ∃ n₀ : EuclideanSpace ℝ (Fin 3), ∀ R ∈ Ω, unitVec (B R) = n₀ := by
  constructor
  · intro hzero
    refine hΩ_open.exists_is_const_of_fderiv_eq_zero hΩ_conn
      (differentiableOn_unitVec_comp hB_diff hB_ne) fun R hR ↦ ?_
    have hR0 := hzero R hR
    rw [geomScalarPotentialBloch_def, mul_eq_zero, or_iff_right (div_pos hcoeff (by norm_num)).ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hR0
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    intro i
    have hi : ‖partialDeriv i (fun x ↦ unitVec (B x)) R‖ = 0 :=
      sq_eq_zero_iff.mp (hR0 i (Finset.mem_univ i))
    simpa [partialDeriv_def] using norm_eq_zero.mp hi
  · rintro ⟨n₀, hn₀⟩ R hR
    have hnhds : (fun x ↦ unitVec (B x)) =ᶠ[𝓝 R] (fun _ ↦ n₀) := by
      filter_upwards [hΩ_open.mem_nhds hR] with x hx; exact hn₀ x hx
    rw [geomScalarPotentialBloch_def]
    have hterm : ∀ i : Fin d, partialDeriv i (fun x ↦ unitVec (B x)) R = 0 := fun i ↦ by
      rw [partialDeriv_congr_nhds i hnhds, partialDeriv_const]
    simp [hterm]

end ReducedHamiltonianAndVGeom

/-! ### Non-Vacuity Instantiation on a Smooth Non-Constant Magnetic Field -/

section NonVacuity

private noncomputable def helixField (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin (R 1), 0, Real.cos (R 1)]

private noncomputable def helixEPlus (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos (R 1 / 2) : ℂ), (Real.sin (R 1 / 2) : ℂ)]

private noncomputable def helixEMinus (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(-Real.sin (R 1 / 2) : ℂ), (Real.cos (R 1 / 2) : ℂ)]

private noncomputable def helixUnitary (R : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (R 1 / 2) : ℂ), (-Real.sin (R 1 / 2) : ℂ);
     (Real.sin (R 1 / 2) : ℂ), (Real.cos (R 1 / 2) : ℂ)]

private lemma norm_helixField (R : EuclideanSpace ℝ (Fin 3)) : ‖helixField R‖ = 1 := by
  suffices ‖helixField R‖ ^ 2 = 1 by nlinarith [norm_nonneg (helixField R)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [helixField, Real.sin_sq_add_cos_sq]

private lemma norm_helixEPlus (R : EuclideanSpace ℝ (Fin 3)) : ‖helixEPlus R‖ = 1 := by
  suffices ‖helixEPlus R‖ ^ 2 = 1 by nlinarith [norm_nonneg (helixEPlus R)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [helixEPlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private lemma norm_helixEMinus (R : EuclideanSpace ℝ (Fin 3)) : ‖helixEMinus R‖ = 1 := by
  suffices ‖helixEMinus R‖ ^ 2 = 1 by nlinarith [norm_nonneg (helixEMinus R)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [helixEMinus, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]

private lemma blochVec_helixEPlus (R : EuclideanSpace ℝ (Fin 3)) :
    blochVec (helixEPlus R) = unitVec (helixField R) := by
  rw [unitVec_def, norm_helixField, inv_one, one_smul]
  have hprod : star (Real.cos (R 1 / 2) : ℂ) * (Real.sin (R 1 / 2) : ℂ) =
      ((Real.sin (R 1) / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    linarith [Real.sin_two_mul (R 1 / 2), congrArg Real.sin (show 2 * (R 1 / 2) = R 1 by ring)]
  have hcos : Real.cos (R 1 / 2) ^ 2 - Real.sin (R 1 / 2) ^ 2 = Real.cos (R 1) := by
    have h := Real.cos_two_mul' (R 1 / 2); rw [show 2 * (R 1 / 2) = R 1 by ring] at h; exact h.symm
  ext i; fin_cases i
  · change blochVec (helixEPlus R) 0 = helixField R 0
    simp only [blochVec_apply_zero, helixEPlus, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hprod, Complex.ofReal_re]; simp [helixField]; ring
  · change blochVec (helixEPlus R) 1 = helixField R 1
    simp only [blochVec_apply_one, helixEPlus, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hprod, Complex.ofReal_im]; simp [helixField]
  · change blochVec (helixEPlus R) 2 = helixField R 2
    simp only [blochVec_apply_two, helixEPlus, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, helixField]
    exact hcos

private lemma blochVec_helixEMinus (R : EuclideanSpace ℝ (Fin 3)) :
    blochVec (helixEMinus R) = -unitVec (helixField R) := by
  rw [unitVec_def, norm_helixField, inv_one, one_smul]
  have hprod : star (-Real.sin (R 1 / 2) : ℂ) * (Real.cos (R 1 / 2) : ℂ) =
      ((-Real.sin (R 1) / 2 : ℝ) : ℂ) := by
    rw [star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg]
    congr 1
    linarith [Real.sin_two_mul (R 1 / 2), congrArg Real.sin (show 2 * (R 1 / 2) = R 1 by ring)]
  have hcos : Real.sin (R 1 / 2) ^ 2 - Real.cos (R 1 / 2) ^ 2 = -Real.cos (R 1) := by
    have h := Real.cos_two_mul' (R 1 / 2); rw [show 2 * (R 1 / 2) = R 1 by ring] at h; linarith
  ext i; fin_cases i
  · change blochVec (helixEMinus R) 0 = -(helixField R 0)
    simp only [blochVec_apply_zero, helixEMinus, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hprod, Complex.ofReal_re]; simp [helixField]; ring
  · change blochVec (helixEMinus R) 1 = -(helixField R 1)
    simp only [blochVec_apply_one, helixEMinus, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hprod, Complex.ofReal_im]; simp [helixField]
  · change blochVec (helixEMinus R) 2 = -(helixField R 2)
    simp only [blochVec_apply_two, helixEMinus, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, helixField]
    exact hcos

/-- Joint non-vacuity check: there exist a smooth non-constant non-vanishing magnetic field `B`,
a smooth `U(2)` gauge frame `U`, normalized eigenstates `e₊, e₋`, and positive `μ, coeff`
satisfying every hypothesis of the Sections 1–3 framework with strictly positive `V_geom`. -/
theorem toyModel_nonvacuous :
    ∃ (μ coeff : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (U : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ)
      (ePlus eMinus : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2))
      (R : EuclideanSpace ℝ (Fin 3)),
      0 < μ ∧ 0 < coeff ∧
      (∃ R' : EuclideanSpace ℝ (Fin 3), B R' ≠ B R) ∧
      (∀ x, B x ≠ 0) ∧
      (∀ x, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ a b, ContDiff ℝ 2 (fun x ↦ U x a b)) ∧
      (∀ x, (U x).toEuclideanLin ketPlus = ePlus x) ∧
      (∀ x, (U x).toEuclideanLin ketMinus = eMinus x) ∧
      (∀ x, (pauliHam μ B x).toEuclideanLin (ePlus x) = ((-μ * ‖B x‖ : ℝ) : ℂ) • ePlus x) ∧
      (∀ x, (pauliHam μ B x).toEuclideanLin (eMinus x) = ((μ * ‖B x‖ : ℝ) : ℂ) • eMinus x) ∧
      (∀ x, blochVec (ePlus x) = unitVec (B x)) ∧
      geomScalarPotential coeff ePlus R = geomScalarPotentialBloch coeff B R ∧
      0 < geomScalarPotential coeff ePlus R := by
  let proj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let halfProj1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (1 / 2 : ℝ) • proj1
  have h1_diff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) 0 :=
    proj1.differentiableAt
  have hlin_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / (2 : ℝ)) = ⇑halfProj1 := by
    ext x; simp [halfProj1, proj1, div_eq_inv_mul]
  have hlin_diff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / (2 : ℝ)) 0 :=
    hlin_eq.symm ▸ halfProj1.differentiableAt
  have he_diff : DifferentiableAt ℝ helixEPlus 0 := by
    rw [differentiableAt_piLp]; intro a; fin_cases a
    · exact Complex.ofRealCLM.differentiableAt.comp 0 hlin_diff.cos
    · exact Complex.ofRealCLM.differentiableAt.comp 0 hlin_diff.sin
  have he_eq : geomScalarPotential 1 helixEPlus 0 = geomScalarPotentialBloch 1 helixField 0 :=
    geomScalarPotential_eq_bloch 1 he_diff (Filter.Eventually.of_forall norm_helixEPlus)
      (Filter.Eventually.of_forall blochVec_helixEPlus)
  refine ⟨1, 1, helixField, helixUnitary, helixEPlus, helixEMinus, 0,
    one_pos, one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, blochVec_helixEPlus, he_eq, ?_⟩
  · refine ⟨!₂[0, Real.pi / 2, 0], fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [helixField] at h0
  · intro x h0; have hn := norm_helixField x; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  · intro x; rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, helixUnitary, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.star_apply, Complex.star_def, map_neg, Complex.conj_ofReal, Matrix.one_apply]
    · simp only [↓reduceIte]; norm_cast; linear_combination Real.cos_sq_add_sin_sq (x 1 / 2)
    · simp only [zero_ne_one, ↓reduceIte]; ring
    · simp only [one_ne_zero, ↓reduceIte]; ring
    · simp only [↓reduceIte]; norm_cast; linear_combination Real.sin_sq_add_cos_sq (x 1 / 2)
  · have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / (2 : ℝ)) :=
      hlin_eq.symm ▸ halfProj1.contDiff
    have hcos : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Real.cos (x 1 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hlin)
    have hsin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Real.sin (x 1 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hlin)
    intro a b; fin_cases a <;> fin_cases b <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, helixUnitary, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hcos
    · exact hsin.neg
    · exact hsin
    · exact hcos
  · intro x; ext i; fin_cases i <;> dsimp only <;>
      · simp only [Fin.zero_eta, Fin.mk_one, helixUnitary, helixEPlus, toEuclideanLin,
          toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show ketPlus.ofLp 0 = 1 from by simp, show ketPlus.ofLp 1 = 0 from by simp]; ring
  · intro x; ext i; fin_cases i <;> dsimp only <;>
      · simp only [Fin.zero_eta, Fin.mk_one, helixUnitary, helixEMinus, toEuclideanLin,
          toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show ketMinus.ofLp 0 = 0 from by simp, show ketMinus.ofLp 1 = 1 from by simp]; ring
  · intro x
    refine (pauliHam_eigen_neg_iff one_ne_zero ?_ (norm_helixEPlus x)).mpr (blochVec_helixEPlus x)
    intro h0; have hn := norm_helixField x; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  · intro x
    refine (pauliHam_eigen_pos_iff one_ne_zero ?_ (norm_helixEMinus x)).mpr (blochVec_helixEMinus x)
    intro h0; have hn := norm_helixField x; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  · rw [he_eq, geomScalarPotentialBloch_def]
    have hunit_eq : (fun x ↦ unitVec (helixField x)) = helixField := by
      ext x i; rw [unitVec_def, norm_helixField, inv_one, one_smul]
    have hB_diff : DifferentiableAt ℝ helixField 0 := by
      rw [differentiableAt_piLp]; intro a; fin_cases a
      · exact h1_diff.sin
      · exact differentiableAt_const 0
      · exact h1_diff.cos
    have hd1 : partialDeriv 1 helixField 0 = !₂[1, 0, 0] := by
      ext a; change partialDeriv 1 helixField 0 a = (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) a
      rw [partialDeriv_euclideanSpace_apply 1 hB_diff a]; fin_cases a <;> dsimp only
      · rw [show (fun x ↦ helixField x ⟨0, by decide⟩) = fun x ↦ Real.sin (proj1 x) from rfl,
          partialDeriv_def, (proj1.hasFDerivAt.sin).fderiv]; simp [proj1]
      · simp [helixField, partialDeriv_const]
      · rw [show (fun x ↦ helixField x ⟨2, by decide⟩) = fun x ↦ Real.cos (proj1 x) from rfl,
          partialDeriv_def, (proj1.hasFDerivAt.cos).fderiv]; simp [proj1]
    have hterm1 : ‖partialDeriv 1 helixField 0‖ ^ 2 = 1 := by
      rw [hd1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    rw [hunit_eq]
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by rw [hterm1]; exact one_pos)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 1)))

end NonVacuity

end Papers.arxiv_2208_03001
