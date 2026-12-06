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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2208_03001.Defs
import Papers.arxiv_2208_03001.BlochPullback
import Papers.arxiv_2208_03001.GeometricTensor
import Papers.arxiv_2208_03001.RaySpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Infinite-Dimensional Molecular Hamiltonian and Quantum Geometric Tensor (Section 6)

Generalizes Section 6 (`mainclean.tex:436-502`, Eqs. (31)–(39)) of Joseph Samuel,
*Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v1`), from finite-dimensional `N`-level matrices to an arbitrary (possibly
infinite-dimensional) complex Hilbert space `ℋ` with unbounded symmetric Hamiltonian
`H_f(R) = T_e + V_ee + V_Ne(R) : ℋ →ₗ.[ℂ] ℋ` (`LinearPMap`) and a `HilbertBasis` of
eigenstates.

## Main declarations

* `Papers.arxiv_2208_03001.linearPMap_add_isFormalAdjoint`,
  `Papers.arxiv_2208_03001.molecularHam_partialDeriv_eq`: symmetry and coordinate derivatives of
  `H_f(R) = H₀ + V_Ne(R)`.
* `Papers.arxiv_2208_03001.hellmann_feynman_hilbert`,
  `Papers.arxiv_2208_03001.hilbert_fubiniStudyHerm_eq_tsum`,
  `Papers.arxiv_2208_03001.quantumGeometricTensorHilbert_eq_fubiniStudyHerm`.
* `Papers.arxiv_2208_03001.quantumGeometricTensorHilbert_conj_symm`,
  `Papers.arxiv_2208_03001.quantumGeometricTensorHilbert_real_part_eq_fubiniStudy`,
  `Papers.arxiv_2208_03001.quantumGeometricTensorHilbert_real_part_posSemidef_and_contraction`,
  `Papers.arxiv_2208_03001.quantumGeometricTensorHilbert_mass_weighted_contraction_nonneg`,
  `Papers.arxiv_2208_03001.quantumGeometricTensorHilbert_imag_part_eq_berryCurvature`.
* `Papers.arxiv_2208_03001.quantumGeometricTensor_eq_hilbert`: finite-dimensional specialization.
* `Papers.arxiv_2208_03001.ell2Bloch_qgt_witness`: infinite-dimensional unbounded witness on
  `ℓ²(ℕ, ℂ)`.

## Source correspondence

Corresponds to Section 6 (`mainclean.tex:436-502`, Eqs. (31)–(39)) of `arXiv:2208.03001v1`.
-/

public section

namespace Papers.arxiv_2208_03001

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace Topology lp

/-! ### Infinite-Dimensional Hilbert Space and Unbounded `LinearPMap` Formulation (§6) -/

section HilbertQuantumGeometricTensor

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma lp_add_apply (f g : ℓ²(ℕ, ℂ)) (k : ℕ) : (f + g) k = f k + g k := rfl

private lemma lp_smul_apply (c : ℂ) (f : ℓ²(ℕ, ℂ)) (k : ℕ) : (c • f) k = c * f k := rfl

private lemma lp_neg_apply (f : ℓ²(ℕ, ℂ)) (k : ℕ) : (-f) k = -f k := rfl

private lemma lp_rsmul_apply (r : ℝ) (f : ℓ²(ℕ, ℂ)) (k : ℕ) : (r • f) k = (r : ℂ) * f k := rfl

private lemma partialDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (c : F) (R : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun _ ↦ c) R = 0 := by
  rw [partialDeriv_def, (hasFDerivAt_const c R).fderiv, zero_apply]

private lemma hilbert_partialDeriv_inner_left_const {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (v : ℋ)
    {f : EuclideanSpace ℝ (Fin d) → ℋ} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ ⟪v, f x⟫_ℂ) R = ⟪v, partialDeriv i f R⟫_ℂ := by
  have hc := (((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt.comp R hf.hasFDerivAt).fderiv
  have hfn : (fun x ↦ ⟪v, f x⟫_ℂ) = ((innerSL ℂ v).restrictScalars ℝ) ∘ f := rfl
  rw [partialDeriv_def, partialDeriv_def, hfn, hc]
  rfl

private lemma hilbert_partialDeriv_inner_eq {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {f g : EuclideanSpace ℝ (Fin d) → ℋ} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ ⟪f x, g x⟫_ℂ) R =
      ⟪partialDeriv i f R, g R⟫_ℂ + ⟪f R, partialDeriv i g R⟫_ℂ := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    fderiv_inner_apply (𝕜 := ℂ) hf hg (EuclideanSpace.basisFun (Fin d) ℝ i), add_comm]

private lemma hilbert_partialDeriv_mul_complex {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ f x * g x) R =
      partialDeriv i f R * g R + f R * partialDeriv i g R := by
  have hc := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  have hfn : (fun x ↦ f x * g x) = f * g := rfl
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, hfn, hc]
  simp [add_comm, mul_comm]

private lemma hilbert_partialDeriv_comm_of_contDiffAt {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {f : EuclideanSpace ℝ (Fin d) → ℋ} {R : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f R) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) R = partialDeriv j (partialDeriv i f) R := by
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ f) R := hf.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) R := hfd_cd.differentiableAt one_ne_zero
  have h1 : partialDeriv i (partialDeriv j f) R =
      fderiv ℝ (fderiv ℝ f) R (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by
    have hfn : partialDeriv j f = fun x ↦
        (ContinuousLinearMap.apply ℝ ℋ (EuclideanSpace.basisFun (Fin d) ℝ j)) (fderiv ℝ f x) := by
      ext x; rw [partialDeriv_def]; rfl
    have hc := ((ContinuousLinearMap.apply ℝ ℋ
      (EuclideanSpace.basisFun (Fin d) ℝ j)).hasFDerivAt.comp R hfd_diff.hasFDerivAt).fderiv
    rw [partialDeriv_def, hfn]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℋ ↦
      L (EuclideanSpace.basisFun (Fin d) ℝ i)) hc
  have h2 : partialDeriv j (partialDeriv i f) R =
      fderiv ℝ (fderiv ℝ f) R (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    have hfn : partialDeriv i f = fun x ↦
        (ContinuousLinearMap.apply ℝ ℋ (EuclideanSpace.basisFun (Fin d) ℝ i)) (fderiv ℝ f x) := by
      ext x; rw [partialDeriv_def]; rfl
    have hc := ((ContinuousLinearMap.apply ℝ ℋ
      (EuclideanSpace.basisFun (Fin d) ℝ i)).hasFDerivAt.comp R hfd_diff.hasFDerivAt).fderiv
    rw [partialDeriv_def, hfn]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℋ ↦
      L (EuclideanSpace.basisFun (Fin d) ℝ j)) hc
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (by simp)
    (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)

/-- Sum of two symmetric partially defined operators (`LinearPMap.IsFormalAdjoint`) is symmetric
on the intersection of their domains (`mainclean.tex:448`, Eq. (32)). -/
theorem linearPMap_add_isFormalAdjoint {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] {T S : ℋ →ₗ.[ℂ] ℋ}
    (hT : T.IsFormalAdjoint T) (hS : S.IsFormalAdjoint S) :
    (T + S).IsFormalAdjoint (T + S) := by
  intro x y
  simp only [LinearPMap.add_apply, inner_add_left, inner_add_right]
  rw [hT ⟨x.1, x.prop.1⟩ ⟨y.1, y.prop.1⟩, hS ⟨x.1, x.prop.2⟩ ⟨y.1, y.prop.2⟩]

/-- For a molecular electronic Hamiltonian `H_f(R) = H₀ + V_Ne(R)` where `H₀ = T_e + V_ee` is
independent of nuclear coordinates `R` (`mainclean.tex:448`, Eq. (32)), `∂ᵢ H_f(R) u` equals
`∂ᵢ V_Ne(R) u` for any `u` in the common domain near `R`. -/
theorem molecularHam_partialDeriv_eq {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (H₀ : ℋ →ₗ.[ℂ] ℋ) (VNe : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ))
    {u : ℋ} {R : EuclideanSpace ℝ (Fin d)} (hu₀ : u ∈ H₀.domain)
    (huV : ∀ᶠ x in 𝓝 R, u ∈ (VNe x).domain) (i : Fin d) :
    partialDeriv i (fun x ↦ pmapApply (H₀ + VNe x) u) R =
      partialDeriv i (fun x ↦ pmapApply (VNe x) u) R := by
  have heq : (fun x ↦ pmapApply (H₀ + VNe x) u) =ᶠ[𝓝 R]
      fun x ↦ H₀ ⟨u, hu₀⟩ + pmapApply (VNe x) u := by
    filter_upwards [huV] with x hx
    have hdom : u ∈ (H₀ + VNe x).domain := ⟨hu₀, hx⟩
    rw [pmapApply_of_mem hdom, LinearPMap.add_apply, pmapApply_of_mem hx]
  rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq, fderiv_const_add, partialDeriv_def]

private lemma differentiableAt_eigenvalue_hilbert {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_diff : DifferentiableAt ℝ e R) (he_norm : ‖e R‖ = 1)
    (hdom : ∀ᶠ x in 𝓝 R, e R ∈ (H x).domain)
    (hH_diff : DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e R)) R)
    (heig : ∀ᶠ x in 𝓝 R, ∃ hx : e x ∈ (H x).domain, H x ⟨e x, hx⟩ = (lam x : ℂ) • e x) :
    DifferentiableAt ℝ lam R := by
  have h_in_1 : ⟪e R, e R⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
  have h_in_diff : DifferentiableAt ℝ (fun x ↦ ⟪e R, e x⟫_ℂ) R :=
    ((innerSL ℂ (e R)).restrictScalars ℝ).differentiableAt.comp R he_diff
  have h_num_diff : DifferentiableAt ℝ (fun x ↦ ⟪pmapApply (H x) (e R), e x⟫_ℂ) R :=
    hH_diff.inner ℂ he_diff
  have h_nz : ∀ᶠ x in 𝓝 R, ⟪e R, e x⟫_ℂ ≠ 0 :=
    h_in_diff.continuousAt.eventually_ne (by rw [h_in_1]; exact one_ne_zero)
  have hlam_eq : ∀ᶠ x in 𝓝 R,
      lam x = (⟪pmapApply (H x) (e R), e x⟫_ℂ / ⟪e R, e x⟫_ℂ).re := by
    filter_upwards [hH_symm, hdom, heig, h_nz] with x hsym hdx ⟨hx, heigx⟩ hxz
    have hmul : ⟪pmapApply (H x) (e R), e x⟫_ℂ = (lam x : ℂ) * ⟪e R, e x⟫_ℂ := by
      rw [pmapApply_of_mem hdx, hsym ⟨e R, hdx⟩ ⟨e x, hx⟩, heigx, inner_smul_right]
    rw [hmul, mul_div_cancel_right₀ _ hxz, Complex.ofReal_re]
  have hinv_diff : DifferentiableAt ℝ (fun x ↦ (⟪e R, e x⟫_ℂ)⁻¹) R := by
    have hne : ⟪e R, e R⟫_ℂ ≠ 0 := by rw [h_in_1]; exact one_ne_zero
    exact (((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp R
      h_in_diff.hasFDerivAt).differentiableAt
  have hdiv_diff : DifferentiableAt ℝ
      (fun x ↦ ⟪pmapApply (H x) (e R), e x⟫_ℂ / ⟪e R, e x⟫_ℂ) R := by
    simp_rw [div_eq_mul_inv]
    exact h_num_diff.fun_mul hinv_diff
  exact (Complex.reCLM.differentiableAt.comp R hdiv_diff).congr_of_eventuallyEq hlam_eq

/-- **General Hilbert-Space Hellmann-Feynman Formula** (`mainclean.tex`, §6):
for any (possibly infinite-dimensional) complex Hilbert space `ℋ` and unbounded symmetric
Hamiltonian family `H : ℝ^d → (ℋ →ₗ.[ℂ] ℋ)`, if `m ≠ n` are non-degenerate eigenstates near
`R`, then `⟨eₘ(R) | ∂ᵢ eₙ(R)⟩ = ⟨eₘ(R) | ∂ᵢ H(R) eₙ(R)⟩ / (λₙ(R) - λₘ(R))`. -/
theorem hellmann_feynman_hilbert {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : ι → EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} {m n : ι} (hmn : m ≠ n)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_orth : Orthonormal ℂ (fun k ↦ e k R)) (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R,
      ∃ hx : e n x ∈ (H x).domain, H x ⟨e n x, hx⟩ = (lam n x : ℂ) • e n x)
    (heig_m : ∃ hx : e m R ∈ (H R).domain, H R ⟨e m R, hx⟩ = (lam m R : ℂ) • e m R)
    (hdom_n : ∀ᶠ x in 𝓝 R, e n R ∈ (H x).domain)
    (hdom_m : ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_n : DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e n R)) R)
    (hH_diff_m : DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (hlam_ne : lam m R ≠ lam n R) (i : Fin d) :
    ⟪e m R, partialDeriv i (e n) R⟫_ℂ =
      ⟪e m R, partialDeriv i (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ /
        ((lam n R - lam m R : ℝ) : ℂ) := by
  have hlam_c : DifferentiableAt ℝ (fun x ↦ (lam n x : ℂ)) R :=
    Complex.ofRealCLM.differentiableAt.comp R
      (differentiableAt_eigenvalue_hilbert hH_symm he_diff (he_orth.1 n) hdom_n hH_diff_n heig_n)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ⟪e m R, e n x⟫_ℂ
  have hg_diff : DifferentiableAt ℝ g R :=
    ((innerSL ℂ (e m R)).restrictScalars ℝ).differentiableAt.comp R he_diff
  have heq_f : ∀ᶠ x in 𝓝 R,
      ⟪pmapApply (H x) (e m R), e n x⟫_ℂ = (lam n x : ℂ) * g x := by
    filter_upwards [hH_symm, hdom_m, heig_n] with x hsym hdm ⟨hx, heigx⟩
    rw [pmapApply_of_mem hdm, hsym ⟨e m R, hdm⟩ ⟨e n x, hx⟩, heigx, inner_smul_right]
  have h_lhs : partialDeriv i (fun x ↦ ⟪pmapApply (H x) (e m R), e n x⟫_ℂ) R =
      partialDeriv i (fun x ↦ (lam n x : ℂ) * g x) R := by
    rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq_f]
  rw [hilbert_partialDeriv_inner_eq hH_diff_m he_diff i,
    hilbert_partialDeriv_mul_complex hlam_c hg_diff i,
    show g R = 0 from he_orth.2 hmn, mul_zero, zero_add,
    hilbert_partialDeriv_inner_left_const (e m R) he_diff i] at h_lhs
  rcases heig_m with ⟨hdm_R, heig_m_R⟩
  have hHm : ⟪pmapApply (H R) (e m R), partialDeriv i (e n) R⟫_ℂ =
      (lam m R : ℂ) * ⟪e m R, partialDeriv i (e n) R⟫_ℂ := by
    rw [pmapApply_of_mem hdm_R, heig_m_R, inner_smul_left, starRingEnd_apply,
      Complex.star_def, Complex.conj_ofReal]
  have hsym_dH : ⟪partialDeriv i (fun x ↦ pmapApply (H x) (e m R)) R, e n R⟫_ℂ =
      ⟪e m R, partialDeriv i (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ := by
    have heq_s : ∀ᶠ x in 𝓝 R,
        ⟪pmapApply (H x) (e m R), e n R⟫_ℂ = ⟪e m R, pmapApply (H x) (e n R)⟫_ℂ := by
      filter_upwards [hH_symm, hdom_m, hdom_n] with x hsym hdm hdn
      rw [pmapApply_of_mem hdm, pmapApply_of_mem hdn, hsym ⟨e m R, hdm⟩ ⟨e n R, hdn⟩]
    have hpd : partialDeriv i (fun x ↦ ⟪pmapApply (H x) (e m R), e n R⟫_ℂ) R =
        partialDeriv i (fun x ↦ ⟪e m R, pmapApply (H x) (e n R)⟫_ℂ) R := by
      rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq_s]
    have hL : partialDeriv i (fun x ↦ ⟪pmapApply (H x) (e m R), e n R⟫_ℂ) R =
        ⟪partialDeriv i (fun x ↦ pmapApply (H x) (e m R)) R, e n R⟫_ℂ := by
      simpa [partialDeriv_const] using
        hilbert_partialDeriv_inner_eq hH_diff_m (differentiableAt_const (e n R)) i
    have hR := hilbert_partialDeriv_inner_left_const (e m R) hH_diff_n i
    rw [hL, hR] at hpd
    exact hpd
  rw [hHm, hsym_dH] at h_lhs
  have hdiff_ne : ((lam n R - lam m R : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]; exact hlam_ne.symm
  have hmul_eq : ((lam n R - lam m R : ℝ) : ℂ) * ⟪e m R, partialDeriv i (e n) R⟫_ℂ =
      ⟪e m R, partialDeriv i (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ := by
    push_cast; linear_combination -h_lhs
  exact (eq_div_iff hdiff_ne).mpr (by rw [mul_comm]; exact hmul_eq)

/-- Completeness relation for the Fubini-Study Hermitian form in a general `HilbertBasis`:
`∑'_{m ≠ n} ⟨∂ᵢ eₙ | eₘ⟩ ⟨eₘ | ∂ⱼ eₙ⟩ = hilbertFubiniStudyHerm eₙ (∂ᵢ eₙ) (∂ⱼ eₙ)`. -/
theorem hilbert_fubiniStudyHerm_eq_tsum {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (b : HilbertBasis ι ℂ ℋ) (e : ι → EuclideanSpace ℝ (Fin d) → ℋ)
    {R : EuclideanSpace ℝ (Fin d)} (hb : ∀ k, b k = e k R)
    (n : ι) (i j : Fin d) :
    HasSum
      (fun m : {m : ι // m ≠ n} ↦
        ⟪partialDeriv i (e n) R, e m.1 R⟫_ℂ * ⟪e m.1 R, partialDeriv j (e n) R⟫_ℂ)
      (hilbertFubiniStudyHerm (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R)) := by
  classical
  let f : ι → ℂ := fun m ↦
    ⟪partialDeriv i (e n) R, e m R⟫_ℂ * ⟪e m R, partialDeriv j (e n) R⟫_ℂ
  have hsum_all : HasSum f ⟪partialDeriv i (e n) R, partialDeriv j (e n) R⟫_ℂ := by
    simpa [f, hb] using
      b.hasSum_inner_mul_inner (partialDeriv i (e n) R) (partialDeriv j (e n) R)
  have hsum_pt : HasSum (fun m : ι ↦ if m = n then f n else 0) (f n) := hasSum_ite_eq n (f n)
  have hsub := hsum_all.sub hsum_pt
  have hind : Set.indicator {m : ι | m ≠ n} f = fun m ↦ f m - if m = n then f n else 0 := by
    ext m
    by_cases hm : m = n
    · subst hm; simp
    · simp [Set.indicator, hm]
  rw [← hind] at hsub
  have hhas_set := (hasSum_subtype_iff_indicator (s := {m : ι | m ≠ n})).2 hsub
  rw [hilbertFubiniStudyHerm_def]
  exact hhas_set

/-- **Hilbert-Space Quantum Geometric Tensor Identity** (`mainclean.tex:478`, Eq. (36)):
for any complex Hilbert space `ℋ` with a `HilbertBasis` of eigenstates `{eₘ(R)}_{m : ι}` of an
unbounded symmetric Hamiltonian `H(R) : ℋ →ₗ.[ℂ] ℋ`, the infinite sum
`quantumGeometricTensorHilbert` converges unconditionally and equals
`hilbertFubiniStudyHerm eₙ (∂ᵢ eₙ) (∂ⱼ eₙ)`. -/
theorem quantumGeometricTensorHilbert_eq_fubiniStudyHerm {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : ι → EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : ι → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (b : HilbertBasis ι ℂ ℋ) (hb : ∀ k, b k = e k R) (n : ι)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R,
      ∃ hx : e n x ∈ (H x).domain, H x ⟨e n x, hx⟩ = (lam n x : ℂ) • e n x)
    (heig_all : ∀ m, ∃ hx : e m R ∈ (H R).domain, H R ⟨e m R, hx⟩ = (lam m R : ℂ) • e m R)
    (hdom_all : ∀ m, ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_all : ∀ m, DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    Summable (fun m : {m : ι // m ≠ n} ↦
      (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H x) (e m.1 R)) R⟫_ℂ *
        ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ) /
      (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2)) ∧
    hilbertFubiniStudyHerm (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      quantumGeometricTensorHilbert e H lam n i j R := by
  have he_orth : Orthonormal ℂ (fun k ↦ e k R) := by
    refine ⟨fun k ↦ ?_, fun i' j' h ↦ ?_⟩
    · dsimp only; rw [← hb k]; exact b.orthonormal.1 k
    · dsimp only; rw [← hb i', ← hb j']; exact b.orthonormal.2 h
  have hterm (m : {m : ι // m ≠ n}) :
      (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H x) (e m.1 R)) R⟫_ℂ *
        ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ) /
      (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2) =
      ⟪partialDeriv i (e n) R, e m.1 R⟫_ℂ * ⟪e m.1 R, partialDeriv j (e n) R⟫_ℂ := by
    have hmn := m.2
    have hfi := hellmann_feynman_hilbert hmn hH_symm he_orth he_diff heig_n (heig_all m.1)
      (hdom_all n) (hdom_all m.1) (hH_diff_all n) (hH_diff_all m.1) (hnondeg m.1 hmn) i
    have hfj := hellmann_feynman_hilbert hmn hH_symm he_orth he_diff heig_n (heig_all m.1)
      (hdom_all n) (hdom_all m.1) (hH_diff_all n) (hH_diff_all m.1) (hnondeg m.1 hmn) j
    have hsym_dH : ⟪e n R, partialDeriv i (fun x ↦ pmapApply (H x) (e m.1 R)) R⟫_ℂ =
        star ⟪e m.1 R, partialDeriv i (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ := by
      have heq_s : ∀ᶠ x in 𝓝 R,
          ⟪e n R, pmapApply (H x) (e m.1 R)⟫_ℂ = ⟪pmapApply (H x) (e n R), e m.1 R⟫_ℂ := by
        filter_upwards [hH_symm, hdom_all n, hdom_all m.1] with x hsym hdn hdm
        rw [pmapApply_of_mem hdn, pmapApply_of_mem hdm, hsym ⟨e n R, hdn⟩ ⟨e m.1 R, hdm⟩]
      have hpd : partialDeriv i (fun x ↦ ⟪e n R, pmapApply (H x) (e m.1 R)⟫_ℂ) R =
          partialDeriv i (fun x ↦ ⟪pmapApply (H x) (e n R), e m.1 R⟫_ℂ) R := by
        rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq_s]
      have hL := hilbert_partialDeriv_inner_left_const (e n R) (hH_diff_all m.1) i
      have hR : partialDeriv i (fun x ↦ ⟪pmapApply (H x) (e n R), e m.1 R⟫_ℂ) R =
          ⟪partialDeriv i (fun x ↦ pmapApply (H x) (e n R)) R, e m.1 R⟫_ℂ := by
        simpa [partialDeriv_const] using hilbert_partialDeriv_inner_eq (hH_diff_all n)
          (differentiableAt_const (e m.1 R)) i
      rw [hL, hR] at hpd
      rw [hpd, Complex.star_def, inner_conj_symm]
    rw [← inner_conj_symm (partialDeriv i (e n) R) (e m.1 R), hfi, hfj, map_div₀,
      ← Complex.star_def, ← hsym_dH, Complex.star_def, Complex.conj_ofReal]
    ring
  have hhas := hilbert_fubiniStudyHerm_eq_tsum b e hb n i j
  have hhas' : HasSum (fun m : {m : ι // m ≠ n} ↦
      (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H x) (e m.1 R)) R⟫_ℂ *
        ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ) /
      (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2))
      (hilbertFubiniStudyHerm (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R)) := by
    simpa only [hterm] using hhas
  rw [quantumGeometricTensorHilbert_def]
  exact ⟨hhas'.summable, hhas'.tsum_eq.symm⟩

/-- Conjugate symmetry `star (𝒱ⱼᵢ(R)) = 𝒱ᵢⱼ(R)` (`mainclean.tex:475`) for
`quantumGeometricTensorHilbert`. -/
theorem quantumGeometricTensorHilbert_conj_symm {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    (e : ι → EuclideanSpace ℝ (Fin d) → ℋ) (lam : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    {R : EuclideanSpace ℝ (Fin d)} (n : ι)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (hdom_all : ∀ m, ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_all : ∀ m, DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (i j : Fin d) :
    star (quantumGeometricTensorHilbert e H lam n j i R) =
      quantumGeometricTensorHilbert e H lam n i j R := by
  have hsym_pair (a b : ι) (k : Fin d) :
      star ⟪e a R, partialDeriv k (fun x ↦ pmapApply (H x) (e b R)) R⟫_ℂ =
        ⟪e b R, partialDeriv k (fun x ↦ pmapApply (H x) (e a R)) R⟫_ℂ := by
    have heq_s : ∀ᶠ x in 𝓝 R,
        ⟪e a R, pmapApply (H x) (e b R)⟫_ℂ = ⟪pmapApply (H x) (e a R), e b R⟫_ℂ := by
      filter_upwards [hH_symm, hdom_all a, hdom_all b] with x hsym hda hdb
      rw [pmapApply_of_mem hda, pmapApply_of_mem hdb, hsym ⟨e a R, hda⟩ ⟨e b R, hdb⟩]
    have hpd : partialDeriv k (fun x ↦ ⟪e a R, pmapApply (H x) (e b R)⟫_ℂ) R =
        partialDeriv k (fun x ↦ ⟪pmapApply (H x) (e a R), e b R⟫_ℂ) R := by
      rw [partialDeriv_def, partialDeriv_def, Filter.EventuallyEq.fderiv_eq heq_s]
    have hL := hilbert_partialDeriv_inner_left_const (e a R) (hH_diff_all b) k
    have hR : partialDeriv k (fun x ↦ ⟪pmapApply (H x) (e a R), e b R⟫_ℂ) R =
        ⟪partialDeriv k (fun x ↦ pmapApply (H x) (e a R)) R, e b R⟫_ℂ := by
      simpa [partialDeriv_const] using
        hilbert_partialDeriv_inner_eq (hH_diff_all a) (differentiableAt_const (e b R)) k
    rw [hL, hR] at hpd
    rw [hpd, Complex.star_def, inner_conj_symm]
  rw [quantumGeometricTensorHilbert_def, quantumGeometricTensorHilbert_def,
    Complex.star_def, ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.conjCLE_apply, ← Complex.star_def, star_div₀, star_mul, star_pow,
    show star ((lam n R - lam m.1 R : ℝ) : ℂ) = ((lam n R - lam m.1 R : ℝ) : ℂ) by
      rw [Complex.star_def, Complex.conj_ofReal],
    hsym_pair n m.1 j, hsym_pair m.1 n i, mul_comm]

/-- Real part of `quantumGeometricTensorHilbert` equals the Fubini-Study pullback metric
(`mainclean.tex:488-491`, Eq. (38)). -/
theorem quantumGeometricTensorHilbert_real_part_eq_fubiniStudy {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : ι → EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : ι → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (b : HilbertBasis ι ℂ ℋ) (hb : ∀ k, b k = e k R) (n : ι)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R,
      ∃ hx : e n x ∈ (H x).domain, H x ⟨e n x, hx⟩ = (lam n x : ℂ) • e n x)
    (heig_all : ∀ m, ∃ hx : e m R ∈ (H R).domain, H R ⟨e m R, hx⟩ = (lam m R : ℂ) • e m R)
    (hdom_all : ∀ m, ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_all : ∀ m, DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    hilbertFubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      ((quantumGeometricTensorHilbert e H lam n i j R +
        quantumGeometricTensorHilbert e H lam n j i R) / 2).re ∧
    hilbertFubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
      (quantumGeometricTensorHilbert e H lam n i j R).re := by
  have h1 := (quantumGeometricTensorHilbert_eq_fubiniStudyHerm b hb n hH_symm he_diff heig_n
    heig_all hdom_all hH_diff_all hnondeg i j).2
  have hre_sym : (quantumGeometricTensorHilbert e H lam n j i R).re =
      (quantumGeometricTensorHilbert e H lam n i j R).re := by
    simpa [Complex.star_def] using congrArg Complex.re
      (quantumGeometricTensorHilbert_conj_symm e lam n hH_symm hdom_all hH_diff_all i j)
  have hre :
      hilbertFubiniStudyMetric (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) =
        (quantumGeometricTensorHilbert e H lam n i j R).re := by
    rw [hilbertFubiniStudyMetric_def, h1]
  refine ⟨?_, hre⟩
  rw [hre]; simp only [Complex.div_ofNat_re, Complex.add_re, hre_sym]; ring

/-- Positive semidefiniteness of `γᵢⱼ = Re 𝒱ᵢⱼ` and nonnegativity of `V_geom = g^{ij} γ_{ij}`
(`mainclean.tex:494-497`, Eq. (39); `mainclean.tex:612-613`) for `quantumGeometricTensorHilbert`. -/
theorem quantumGeometricTensorHilbert_real_part_posSemidef_and_contraction {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : ι → EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : ι → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (b : HilbertBasis ι ℂ ℋ) (hb : ∀ k, b k = e k R) (n : ι)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R,
      ∃ hx : e n x ∈ (H x).domain, H x ⟨e n x, hx⟩ = (lam n x : ℂ) • e n x)
    (heig_all : ∀ m, ∃ hx : e m R ∈ (H R).domain, H R ⟨e m R, hx⟩ = (lam m R : ℂ) • e m R)
    (hdom_all : ∀ m, ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_all : ∀ m, DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) :
    (Matrix.of fun i j ↦ (quantumGeometricTensorHilbert e H lam n i j R).re).PosSemidef ∧
    (∀ {gInv : Matrix (Fin d) (Fin d) ℝ}, gInv.PosSemidef →
      0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        gInv i j * ((quantumGeometricTensorHilbert e H lam n i j R +
          quantumGeometricTensorHilbert e H lam n j i R) / 2).re) ∧
    (∀ {coeff : ℝ}, 0 ≤ coeff →
      coeff * ∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          (quantumGeometricTensorHilbert e H lam n i j R).re =
        hilbertGeomScalarPotential coeff (e n) R ∧
      0 ≤ hilbertGeomScalarPotential coeff (e n) R) := by
  have he_norm : ‖e n R‖ = 1 := by rw [← hb n]; exact b.orthonormal.1 n
  have hreal (i j : Fin d) := quantumGeometricTensorHilbert_real_part_eq_fubiniStudy b hb n
    hH_symm he_diff heig_n heig_all hdom_all hH_diff_all hnondeg i j
  have hfs_self (v : ℋ) : hilbertFubiniStudyMetric (e n R) v v =
      ‖v‖ ^ 2 - ‖⟪e n R, v⟫_ℂ‖ ^ 2 := by
    have hv_self : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
    rw [hilbertFubiniStudyMetric_def, hilbertFubiniStudyHerm_def, Complex.sub_re, hv_self,
      ← inner_conj_symm v (e n R), ← Complex.star_def, star_mul_self_complex, Complex.ofReal_re]
  have hfs_symm (u v : ℋ) :
      hilbertFubiniStudyMetric (e n R) u v = hilbertFubiniStudyMetric (e n R) v u := by
    have hconj : star (hilbertFubiniStudyHerm (e n R) v u) =
        hilbertFubiniStudyHerm (e n R) u v := by
      rw [hilbertFubiniStudyHerm_def, hilbertFubiniStudyHerm_def, star_sub, star_mul,
        Complex.star_def, inner_conj_symm, inner_conj_symm, inner_conj_symm, mul_comm]
    simpa [hilbertFubiniStudyMetric_def, Complex.star_def] using (congrArg Complex.re hconj).symm
  have hfs_proj (u v : ℋ) :
      hilbertFubiniStudyHerm (e n R) u v =
        ⟪u - ⟪e n R, u⟫_ℂ • e n R, v - ⟪e n R, v⟫_ℂ • e n R⟫_ℂ := by
    have h1 : ⟪e n R, e n R⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
    rw [hilbertFubiniStudyHerm_def, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, h1,
      ← inner_conj_symm u (e n R), ← Complex.star_def]
    ring
  have hpsd : (Matrix.of fun i j ↦
      (quantumGeometricTensorHilbert e H lam n i j R).re).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [← (hreal j i).2, ← (hreal i j).2, hfs_symm]
    let w : Fin d → ℋ := fun i ↦
      partialDeriv i (e n) R - ⟪e n R, partialDeriv i (e n) R⟫_ℂ • e n R
    have hsq : ((‖∑ i : Fin d, (c i : ℂ) • w i‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ i : Fin d, (c i : ℂ) • w i, ∑ j : Fin d, (c j : ℂ) • w j⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have hre := congrArg Complex.re hsq
    rw [Complex.ofReal_re, sum_inner, Complex.re_sum] at hre
    have hquad : star c ⬝ᵥ ((Matrix.of fun i j ↦
        (quantumGeometricTensorHilbert e H lam n i j R).re) *ᵥ c) =
        ‖∑ i : Fin d, (c i : ℂ) • w i‖ ^ 2 := by
      rw [hre]
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, Finset.mul_sum,
        inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul]
      rw [← (hreal i j).2, hilbertFubiniStudyMetric_def, hfs_proj]; ring
    rw [hquad]; exact sq_nonneg _
  refine ⟨hpsd, ?_, ?_⟩
  · intro gInv hg
    refine (contraction_posSemidef_nonneg hg hpsd).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.of_apply]; rw [← (hreal i j).2, (hreal i j).1]
  · intro coeff hcoeff
    have hgeom : coeff * ∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          (quantumGeometricTensorHilbert e H lam n i j R).re =
        hilbertGeomScalarPotential coeff (e n) R := by
      rw [hilbertGeomScalarPotential_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [← (hreal i i).2, hfs_self]
    have hone : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simp, fun c ↦ ?_⟩
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, star_trivial]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i)
    exact ⟨hgeom,
      hgeom ▸ mul_nonneg hcoeff (contraction_posSemidef_nonneg hone hpsd)⟩

/-- Mass-weighted nuclear inverse metric contraction (`mainclean.tex`, §6 lines 498–501 and
§8 lines 610–614) in a general complex Hilbert space `ℋ`. -/
theorem quantumGeometricTensorHilbert_mass_weighted_contraction_nonneg {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : ι → EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : ι → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (b : HilbertBasis ι ℂ ℋ) (hb : ∀ k, b k = e k R) (n : ι)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_diff : DifferentiableAt ℝ (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R,
      ∃ hx : e n x ∈ (H x).domain, H x ⟨e n x, hx⟩ = (lam n x : ℂ) • e n x)
    (heig_all : ∀ m, ∃ hx : e m R ∈ (H R).domain, H R ⟨e m R, hx⟩ = (lam m R : ℂ) • e m R)
    (hdom_all : ∀ m, ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_all : ∀ m, DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R)
    (hbar : ℝ) {mass : Fin d → ℝ} (hmass : ∀ i, 0 < mass i) :
    0 ≤ ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
        (quantumGeometricTensorHilbert e H lam n i i R).re ∧
      ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
          (quantumGeometricTensorHilbert e H lam n i i R).re =
        ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
          (‖partialDeriv i (e n) R‖ ^ 2 - ‖⟪e n R, partialDeriv i (e n) R⟫_ℂ‖ ^ 2) := by
  have hreal (i : Fin d) := quantumGeometricTensorHilbert_real_part_eq_fubiniStudy b hb n
    hH_symm he_diff heig_n heig_all hdom_all hH_diff_all hnondeg i i
  have hfs_self (v : ℋ) : hilbertFubiniStudyMetric (e n R) v v =
      ‖v‖ ^ 2 - ‖⟪e n R, v⟫_ℂ‖ ^ 2 := by
    have hv_self : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
    rw [hilbertFubiniStudyMetric_def, hilbertFubiniStudyHerm_def, Complex.sub_re, hv_self,
      ← inner_conj_symm v (e n R), ← Complex.star_def, star_mul_self_complex, Complex.ofReal_re]
  have hsum : ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
        (quantumGeometricTensorHilbert e H lam n i i R).re =
      ∑ i : Fin d, (hbar ^ 2 / (2 * mass i)) *
        (‖partialDeriv i (e n) R‖ ^ 2 - ‖⟪e n R, partialDeriv i (e n) R⟫_ℂ‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hreal i).2, hfs_self]
  refine ⟨?_, hsum⟩
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (sq_nonneg hbar)
    (mul_nonneg two_pos.le (hmass i).le)) ?_
  rw [← (hreal i).2, hfs_self]
  have he_norm : ‖e n R‖ = 1 := by rw [← hb n]; exact b.orthonormal.1 n
  have hcs : ‖⟪e n R, partialDeriv i (e n) R⟫_ℂ‖ ≤ ‖partialDeriv i (e n) R‖ := by
    simpa [he_norm] using norm_inner_le_norm (e n R) (partialDeriv i (e n) R)
  nlinarith [norm_nonneg (partialDeriv i (e n) R),
    norm_nonneg ⟪e n R, partialDeriv i (e n) R⟫_ℂ]

/-- Imaginary part of `quantumGeometricTensorHilbert` equals the Berry curvature
(`mainclean.tex:482-485`, Eq. (37)). -/
theorem quantumGeometricTensorHilbert_imag_part_eq_berryCurvature {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ)}
    {e : ι → EuclideanSpace ℝ (Fin d) → ℋ}
    {lam : ι → EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (b : HilbertBasis ι ℂ ℋ) (hb : ∀ k, b k = e k R) (n : ι)
    (hH_symm : ∀ᶠ x in 𝓝 R, (H x).IsFormalAdjoint (H x))
    (he_norm : ∀ᶠ x in 𝓝 R, ‖e n x‖ = 1) (he_c2 : ContDiffAt ℝ 2 (e n) R)
    (heig_n : ∀ᶠ x in 𝓝 R,
      ∃ hx : e n x ∈ (H x).domain, H x ⟨e n x, hx⟩ = (lam n x : ℂ) • e n x)
    (heig_all : ∀ m, ∃ hx : e m R ∈ (H R).domain, H R ⟨e m R, hx⟩ = (lam m R : ℂ) • e m R)
    (hdom_all : ∀ m, ∀ᶠ x in 𝓝 R, e m R ∈ (H x).domain)
    (hH_diff_all : ∀ m, DifferentiableAt ℝ (fun x ↦ pmapApply (H x) (e m R)) R)
    (hnondeg : ∀ m, m ≠ n → lam m R ≠ lam n R) (i j : Fin d) :
    ((quantumGeometricTensorHilbert e H lam n i j R -
        quantumGeometricTensorHilbert e H lam n j i R) / (2 * I)).re =
      (quantumGeometricTensorHilbert e H lam n i j R).im ∧
    berryCurvatureFromConn (hilbertBerryConnection (e n)) i j R =
      quantumGeometricTensorHilbert e H lam n i j R -
        quantumGeometricTensorHilbert e H lam n j i R := by
  have he_diff : DifferentiableAt ℝ (e n) R := he_c2.differentiableAt (by simp)
  have hconj := quantumGeometricTensorHilbert_conj_symm e lam n hH_symm hdom_all hH_diff_all j i
  have hre_sym : (quantumGeometricTensorHilbert e H lam n j i R).re =
      (quantumGeometricTensorHilbert e H lam n i j R).re := by
    simpa [Complex.star_def] using (congrArg Complex.re hconj).symm
  have him_sym : (quantumGeometricTensorHilbert e H lam n j i R).im =
      -(quantumGeometricTensorHilbert e H lam n i j R).im := by
    simpa [Complex.star_def] using (congrArg Complex.im hconj).symm
  have him_eq : ((quantumGeometricTensorHilbert e H lam n i j R -
      quantumGeometricTensorHilbert e H lam n j i R) / (2 * I)).re =
      (quantumGeometricTensorHilbert e H lam n i j R).im := by
    have hsub : quantumGeometricTensorHilbert e H lam n i j R -
        quantumGeometricTensorHilbert e H lam n j i R =
        (2 * I) * ((quantumGeometricTensorHilbert e H lam n i j R).im : ℂ) := by
      apply Complex.ext
      · simp [hre_sym]
      · simp [him_sym]; ring
    rw [hsub, mul_div_cancel_left₀ _ (by simp [I_ne_zero]), Complex.ofReal_re]
  refine ⟨him_eq, ?_⟩
  rcases contDiffAt_succ_iff_hasFDerivAt.mp he_c2 with ⟨f', ⟨u, hu, hfu⟩, hf'⟩
  have hpd_diff (k : Fin d) : DifferentiableAt ℝ (partialDeriv k (e n)) R := by
    have heq : ∀ᶠ x in 𝓝 R,
        partialDeriv k (e n) x = f' x (EuclideanSpace.basisFun (Fin d) ℝ k) :=
      Filter.eventually_of_mem hu fun x hx ↦ by rw [partialDeriv_def, (hfu x hx).fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℋ
      (EuclideanSpace.basisFun (Fin d) ℝ k)).differentiableAt.comp R
        (hf'.differentiableAt (by simp))).congr_of_eventuallyEq heq
  have hre_zero (k : Fin d) : (⟪e n R, partialDeriv k (e n) R⟫_ℂ).re = 0 := by
    have hconst : ∀ᶠ x in 𝓝 R, ⟪e n x, e n x⟫_ℂ = (1 : ℂ) := by
      filter_upwards [he_norm] with x hx; rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    have hpd : partialDeriv k (fun x ↦ ⟪e n x, e n x⟫_ℂ) R = 0 := by
      rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq hconst,
        (hasFDerivAt_const (1 : ℂ) R).fderiv, zero_apply]
    rw [hilbert_partialDeriv_inner_eq he_diff he_diff k] at hpd
    have hre := congrArg Complex.re hpd
    rw [← inner_conj_symm (partialDeriv k (e n) R) (e n R), Complex.add_re, Complex.conj_re,
      Complex.zero_re] at hre
    linarith
  have hanti (k : Fin d) :
      ⟪partialDeriv k (e n) R, e n R⟫_ℂ = -⟪e n R, partialDeriv k (e n) R⟫_ℂ := by
    rw [← inner_conj_symm (partialDeriv k (e n) R) (e n R)]
    apply Complex.ext <;> simp [-inner_conj_symm, hre_zero k]
  have hconn (a b_idx : Fin d) :
      partialDeriv a (hilbertBerryConnection (e n) b_idx) R =
        ⟪partialDeriv a (e n) R, partialDeriv b_idx (e n) R⟫_ℂ +
          ⟪e n R, partialDeriv a (partialDeriv b_idx (e n)) R⟫_ℂ := by
    have hfun : hilbertBerryConnection (e n) b_idx =
        fun x ↦ ⟪e n x, partialDeriv b_idx (e n) x⟫_ℂ := by
      ext x; exact hilbertBerryConnection_def (e n) b_idx x
    rw [hfun]; exact hilbert_partialDeriv_inner_eq he_diff (hpd_diff b_idx) a
  have hcurv : berryCurvatureFromConn (hilbertBerryConnection (e n)) i j R =
      hilbertFubiniStudyHerm (e n R) (partialDeriv i (e n) R) (partialDeriv j (e n) R) -
        hilbertFubiniStudyHerm (e n R) (partialDeriv j (e n) R) (partialDeriv i (e n) R) := by
    rw [berryCurvatureFromConn_def, hconn i j, hconn j i,
      hilbert_partialDeriv_comm_of_contDiffAt he_c2 i j,
      hilbertFubiniStudyHerm_def, hilbertFubiniStudyHerm_def, hanti i, hanti j]
    ring
  have hv (a b_idx : Fin d) := (quantumGeometricTensorHilbert_eq_fubiniStudyHerm b hb n hH_symm
    he_diff heig_n heig_all hdom_all hH_diff_all hnondeg a b_idx).2
  rw [hcurv, hv i j, hv j i]

/-- Exact identification of the finite-dimensional `N`-level matrix `quantumGeometricTensor`
with the Hilbert-space `quantumGeometricTensorHilbert` for `(H x).toEuclideanLin.toPMap ⊤`. -/
theorem quantumGeometricTensor_eq_hilbert {d N : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ}
    (e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N))
    (lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (hH_diff : ∀ R a b, DifferentiableAt ℝ (fun x ↦ H x a b) R)
    (n : Fin N) (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    quantumGeometricTensor e H lam n i j R =
      quantumGeometricTensorHilbert e
        (fun x ↦ (H x).toEuclideanLin.toPMap ⊤) lam n i j R := by
  let H' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℂ (Fin N) →ₗ.[ℂ] EuclideanSpace ℂ (Fin N)) :=
    fun x ↦ (H x).toEuclideanLin.toPMap ⊤
  have hpd (u : EuclideanSpace ℂ (Fin N)) (k : Fin d) :
      partialDeriv k (fun x ↦ pmapApply (H' x) u) R =
        (matrixPartialDeriv k H R).toEuclideanLin u := by
    have heq : (fun x ↦ pmapApply (H' x) u) = fun x ↦ (H x).toEuclideanLin u := by
      funext x; exact pmapApply_of_mem (show u ∈ (H' x).domain from trivial)
    rw [heq]
    have hdiff : DifferentiableAt ℝ (fun x ↦ (H x).toEuclideanLin u) R := by
      rw [differentiableAt_piLp]
      intro a
      have hrow : (fun x ↦ ((H x).toEuclideanLin u) a) =
          fun x ↦ ∑ b : Fin N, H x a b * u b := by
        ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hrow]
      exact DifferentiableAt.fun_sum fun b _ ↦ (hH_diff R a b).mul_const (u b)
    ext a
    have hproj : partialDeriv k (fun x ↦ ((H x).toEuclideanLin u) a) R =
        (partialDeriv k (fun x ↦ (H x).toEuclideanLin u) R) a := by
      have hc := (((EuclideanSpace.proj (𝕜 := ℂ) a :
        EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp R
          hdiff.hasFDerivAt).fderiv
      have hfn : (fun x ↦ ((H x).toEuclideanLin u) a) =
          ((EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ) ∘
            (fun x ↦ (H x).toEuclideanLin u) := rfl
      rw [partialDeriv_def, partialDeriv_def, hfn, hc]
      rfl
    rw [← hproj]
    have hrow : (fun x ↦ ((H x).toEuclideanLin u) a) =
        fun x ↦ ∑ b : Fin N, H x a b * u b := by
      ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hrow]
    have hd : HasFDerivAt (fun x ↦ ∑ b : Fin N, H x a b * u b)
        (∑ b : Fin N, (fderiv ℝ (fun x ↦ H x a b) R).smulRight (u b)) R := by
      refine HasFDerivAt.fun_sum fun b _ ↦ ?_
      convert ((hH_diff R a b).hasFDerivAt.mul_const (u b)) using 1
      ext v; simp [mul_comm]
    rw [partialDeriv_def, hd.fderiv]
    simp [matrixPartialDeriv_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      partialDeriv_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
  rw [quantumGeometricTensor_def, quantumGeometricTensorHilbert_def, tsum_fintype]
  have hpd_term : (fun m : {m : Fin N // m ≠ n} ↦
      (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H' x) (e m.1 R)) R⟫_ℂ *
        ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H' x) (e n R)) R⟫_ℂ) /
      (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2)) =
      fun m : {m : Fin N // m ≠ n} ↦
        (⟪e n R, (matrixPartialDeriv i H R).toEuclideanLin (e m.1 R)⟫_ℂ *
          ⟪e m.1 R, (matrixPartialDeriv j H R).toEuclideanLin (e n R)⟫_ℂ) /
        (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2) := by
    funext m; rw [hpd (e m.1 R) i, hpd (e n R) j]
  change _ = ∑ m : {m : Fin N // m ≠ n},
      (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H' x) (e m.1 R)) R⟫_ℂ *
        ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H' x) (e n R)) R⟫_ℂ) /
      (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2)
  rw [hpd_term]
  exact Finset.sum_subtype (Finset.univ.erase n) (fun m ↦ by simp)
    (fun m ↦ (⟪e n R, (matrixPartialDeriv i H R).toEuclideanLin (e m R)⟫_ℂ *
      ⟪e m R, (matrixPartialDeriv j H R).toEuclideanLin (e n R)⟫_ℂ) /
      (((lam n R - lam m R : ℝ) : ℂ) ^ 2))

/-! #### Infinite-Dimensional Unbounded Witness on `ℓ²(ℕ, ℂ)` -/

private noncomputable def ell2UnitaryApply (R : EuclideanSpace ℝ (Fin 2)) (u : ℓ²(ℕ, ℂ)) :
    ℕ → ℂ := fun k ↦
  if k = 0 then (Real.cos (R 0 / 2) : ℂ) * u 0 - (Real.sin (R 0 / 2) : ℂ) * u 1
  else if k = 1 then
    Complex.exp (I * (R 1 : ℂ)) *
      ((Real.sin (R 0 / 2) : ℂ) * u 0 + (Real.cos (R 0 / 2) : ℂ) * u 1)
  else u k

private noncomputable def ell2UnitaryInvApply (R : EuclideanSpace ℝ (Fin 2)) (u : ℓ²(ℕ, ℂ)) :
    ℕ → ℂ := fun k ↦
  if k = 0 then (Real.cos (R 0 / 2) : ℂ) * u 0 +
      Complex.exp (-I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ) * u 1
  else if k = 1 then -(Real.sin (R 0 / 2) : ℂ) * u 0 +
      Complex.exp (-I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ) * u 1
  else u k

private lemma ell2Unitary_pair_normSq (R : EuclideanSpace ℝ (Fin 2)) (a b : ℂ) :
    ‖(Real.cos (R 0 / 2) : ℂ) * a - (Real.sin (R 0 / 2) : ℂ) * b‖ ^ 2 +
      ‖Complex.exp (I * (R 1 : ℂ)) *
        ((Real.sin (R 0 / 2) : ℂ) * a + (Real.cos (R 0 / 2) : ℂ) * b)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hexp : ‖Complex.exp (I * (R 1 : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (R 1)
  rw [norm_mul, hexp, one_mul]
  have h1 : ((‖(Real.cos (R 0 / 2) : ℂ) * a - (Real.sin (R 0 / 2) : ℂ) * b‖ ^ 2 : ℝ) : ℂ) =
      star ((Real.cos (R 0 / 2) : ℂ) * a - (Real.sin (R 0 / 2) : ℂ) * b) *
        ((Real.cos (R 0 / 2) : ℂ) * a - (Real.sin (R 0 / 2) : ℂ) * b) :=
    (star_mul_self_complex _).symm
  have h2 : ((‖(Real.sin (R 0 / 2) : ℂ) * a + (Real.cos (R 0 / 2) : ℂ) * b‖ ^ 2 : ℝ) : ℂ) =
      star ((Real.sin (R 0 / 2) : ℂ) * a + (Real.cos (R 0 / 2) : ℂ) * b) *
        ((Real.sin (R 0 / 2) : ℂ) * a + (Real.cos (R 0 / 2) : ℂ) * b) :=
    (star_mul_self_complex _).symm
  have hsum : ((‖(Real.cos (R 0 / 2) : ℂ) * a - (Real.sin (R 0 / 2) : ℂ) * b‖ ^ 2 +
      ‖(Real.sin (R 0 / 2) : ℂ) * a + (Real.cos (R 0 / 2) : ℂ) * b‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, h1, h2, Complex.ofReal_add,
      ← star_mul_self_complex a, ← star_mul_self_complex b]
    simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    have htrig : (Real.cos (R 0 / 2) : ℂ) ^ 2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (R 0 / 2)
    linear_combination ((starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b) * htrig
  exact Complex.ofReal_injective hsum

private lemma ell2Unitary_memℓp (R : EuclideanSpace ℝ (Fin 2)) (u : ℓ²(ℕ, ℂ)) :
    Memℓp (ell2UnitaryApply R u) 2 := by
  have hu := lp.memℓp u
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hu ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu ⊢
  exact (summable_nat_add_iff 2).mp
    (((summable_nat_add_iff 2).mpr hu).congr fun k ↦ by simp [ell2UnitaryApply])

private lemma ell2UnitaryInv_memℓp (R : EuclideanSpace ℝ (Fin 2)) (u : ℓ²(ℕ, ℂ)) :
    Memℓp (ell2UnitaryInvApply R u) 2 := by
  have hu := lp.memℓp u
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hu ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu ⊢
  exact (summable_nat_add_iff 2).mp
    (((summable_nat_add_iff 2).mpr hu).congr fun k ↦ by simp [ell2UnitaryInvApply])

/-- Unitary operator on `ℓ²(ℕ, ℂ)` rotating modes `0, 1` onto the Bloch eigenbasis and fixing
modes `k ≥ 2`. -/
noncomputable def ell2BlochUnitary (R : EuclideanSpace ℝ (Fin 2)) :
    ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) where
  toFun u := ⟨ell2UnitaryApply R u, ell2Unitary_memℓp R u⟩
  invFun u := ⟨ell2UnitaryInvApply R u, ell2UnitaryInv_memℓp R u⟩
  map_add' u v := by
    ext k; simp only [lp.coeFn_add, Pi.add_apply]
    rcases k with _ | _ | k <;> simp [ell2UnitaryApply] <;> ring
  map_smul' c u := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases k with _ | _ | k <;> simp [ell2UnitaryApply] <;> ring
  left_inv u := by
    ext k
    rcases k with _ | _ | k
    · simp only [ell2UnitaryInvApply, ell2UnitaryApply, ↓reduceIte]
      have hexp : Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have htrig : (Real.cos (R 0 / 2) : ℂ) ^ 2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (R 0 / 2)
      calc (Real.cos (R 0 / 2) : ℂ) * ((Real.cos (R 0 / 2) : ℂ) * u 0 -
              (Real.sin (R 0 / 2) : ℂ) * u 1) +
            Complex.exp (-I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ) *
              (Complex.exp (I * (R 1 : ℂ)) * ((Real.sin (R 0 / 2) : ℂ) * u 0 +
                (Real.cos (R 0 / 2) : ℂ) * u 1))
          = ((Real.cos (R 0 / 2) : ℂ) ^ 2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 *
              (Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)))) * u 0 +
            (Real.cos (R 0 / 2) : ℂ) * (Real.sin (R 0 / 2) : ℂ) *
              (Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)) - 1) * u 1 := by ring
        _ = u 0 := by rw [hexp]; linear_combination u 0 * htrig
    · simp only [ell2UnitaryInvApply, ell2UnitaryApply, ↓reduceIte, one_ne_zero]
      have hexp : Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have htrig : (Real.cos (R 0 / 2) : ℂ) ^ 2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (R 0 / 2)
      calc -(Real.sin (R 0 / 2) : ℂ) * ((Real.cos (R 0 / 2) : ℂ) * u 0 -
              (Real.sin (R 0 / 2) : ℂ) * u 1) +
            Complex.exp (-I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ) *
              (Complex.exp (I * (R 1 : ℂ)) * ((Real.sin (R 0 / 2) : ℂ) * u 0 +
                (Real.cos (R 0 / 2) : ℂ) * u 1))
          = (Real.sin (R 0 / 2) : ℂ) * (Real.cos (R 0 / 2) : ℂ) *
              (Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)) - 1) * u 0 +
            ((Real.sin (R 0 / 2) : ℂ) ^ 2 + (Real.cos (R 0 / 2) : ℂ) ^ 2 *
              (Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)))) * u 1 := by ring
        _ = u 1 := by rw [hexp]; linear_combination u 1 * htrig
    · simp [ell2UnitaryInvApply, ell2UnitaryApply]
  right_inv u := by
    ext k
    rcases k with _ | _ | k
    · simp only [ell2UnitaryApply, ell2UnitaryInvApply, ↓reduceIte, one_ne_zero]
      have htrig : (Real.cos (R 0 / 2) : ℂ) ^ 2 + (Real.sin (R 0 / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (R 0 / 2)
      linear_combination u 0 * htrig
    · simp only [ell2UnitaryApply, ell2UnitaryInvApply, ↓reduceIte, one_ne_zero]
      have hexp : Complex.exp (I * (R 1 : ℂ)) * Complex.exp (-I * (R 1 : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have htrig : (Real.sin (R 0 / 2) : ℂ) ^ 2 + (Real.cos (R 0 / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq (R 0 / 2)
      calc Complex.exp (I * (R 1 : ℂ)) * ((Real.sin (R 0 / 2) : ℂ) *
              ((Real.cos (R 0 / 2) : ℂ) * u 0 +
                Complex.exp (-I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ) * u 1) +
              (Real.cos (R 0 / 2) : ℂ) * (-(Real.sin (R 0 / 2) : ℂ) * u 0 +
                Complex.exp (-I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ) * u 1))
          = ((Real.sin (R 0 / 2) : ℂ) ^ 2 + (Real.cos (R 0 / 2) : ℂ) ^ 2) *
              (Complex.exp (I * (R 1 : ℂ)) * Complex.exp (-I * (R 1 : ℂ))) * u 1 := by ring
        _ = u 1 := by rw [hexp]; linear_combination u 1 * htrig
    · simp [ell2UnitaryApply, ell2UnitaryInvApply]
  norm_map' u := by
    have hsq_u : ‖u‖ ^ 2 = ∑' k : ℕ, ‖u k‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
    let v : ℓ²(ℕ, ℂ) := ⟨ell2UnitaryApply R u, ell2Unitary_memℓp R u⟩
    have hsq_v : ‖v‖ ^ 2 = ∑' k : ℕ, ‖v k‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
    have hsu : Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
      have hu := lp.memℓp u
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hu
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hu
    have hsv : Summable (fun k : ℕ ↦ ‖v k‖ ^ 2) := by
      have hv := lp.memℓp v
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hv
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hv
    have hsplit_u := hsu.sum_add_tsum_nat_add 2
    have hsplit_v := hsv.sum_add_tsum_nat_add 2
    have htail : (∑' k : ℕ, ‖v (k + 2)‖ ^ 2) = ∑' k : ℕ, ‖u (k + 2)‖ ^ 2 := by
      refine tsum_congr fun k ↦ ?_; simp [v, ell2UnitaryApply]
    have hhead : (∑ k ∈ Finset.range 2, ‖v k‖ ^ 2) =
        ∑ k ∈ Finset.range 2, ‖u k‖ ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      exact ell2Unitary_pair_normSq R (u 0) (u 1)
    have hnorm_sq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [hsq_v, hsq_u, ← hsplit_v, ← hsplit_u, hhead, htail]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hnorm_sq

/-- Hilbert basis `{eₖ(R)}_{k ∈ ℕ}` of `ℓ²(ℕ, ℂ)` for the infinite-dimensional witness. -/
noncomputable def ell2BlochBasis (R : EuclideanSpace ℝ (Fin 2)) :
    HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) :=
  HilbertBasis.ofRepr (ell2BlochUnitary R).symm

/-- `k`-th eigenstate `eₖ(R)` in `ℓ²(ℕ, ℂ)`. -/
noncomputable def ell2BlochEigenstate (k : ℕ) (R : EuclideanSpace ℝ (Fin 2)) : ℓ²(ℕ, ℂ) :=
  ell2BlochBasis R k

/-- Unbounded `R`-independent operator `H₀` on `ℓ²(ℕ, ℂ)` acting as `(k + 1)²` on modes `k ≥ 2`
and `0` on modes `0, 1`, with dense Sobolev-like domain `{u | ∑' k, ‖((k + 1)^2) u k‖^2 < ∞}`. -/
noncomputable def ell2KineticPlusEE : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) where
  domain :=
    { carrier := {u | Memℓp (fun k : ℕ ↦ if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * u k) 2}
      zero_mem' := by
        change Memℓp (fun k : ℕ ↦ if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * (0 : ℓ²(ℕ, ℂ)) k) 2
        simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero, ite_self]
        exact lp.memℓp (0 : ℓ²(ℕ, ℂ))
      add_mem' := fun {u v} hu hv ↦ by
        have h : (fun k : ℕ ↦ if k < 2 then (0 : ℂ) else
            ((k + 1 : ℝ) ^ 2 : ℂ) * (u + v) k) =
            (fun k : ℕ ↦ if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * u k) +
            (fun k : ℕ ↦ if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * v k) := by
          ext k
          by_cases hk : k < 2
          · simp [hk, show k ≤ 1 by omega]
          · simp only [hk, ↓reduceIte, Pi.add_apply, lp.coeFn_add, mul_add]
        change Memℓp _ 2
        rw [h]; exact hu.add hv
      smul_mem' := fun c {u} hu ↦ by
        have h : (fun k : ℕ ↦ if k < 2 then (0 : ℂ) else
            ((k + 1 : ℝ) ^ 2 : ℂ) * (c • u) k) =
            c • (fun k : ℕ ↦ if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * u k) := by
          ext k
          by_cases hk : k < 2
          · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero]
          · simp only [hk, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            ring
        change Memℓp _ 2
        rw [h]; exact hu.const_smul c }
  toFun :=
    { toFun := fun u ↦
        ⟨fun k : ℕ ↦ if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * u.1 k, u.2⟩
      map_add' := fun u v ↦ by
        ext k; simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add]
        by_cases hk : k < 2 <;> simp [hk, mul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
          RingHom.id_apply]
        by_cases hk : k < 2
        · simp [hk]
        · simp only [hk, ↓reduceIte]; ring }

private noncomputable def ell2PotentialVNeLM (R : EuclideanSpace ℝ (Fin 2)) :
    ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun u := ⟨fun k ↦
    if k = 0 then sphereBlochHam R 0 0 * u 0 + sphereBlochHam R 0 1 * u 1
    else if k = 1 then sphereBlochHam R 1 0 * u 0 + sphereBlochHam R 1 1 * u 1
    else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_nat_add_iff 2).mp (by simp [summable_zero])⟩
  map_add' u v := by
    ext k; simp only [lp.coeFn_add, Pi.add_apply]; rcases k with _ | _ | k <;> simp <;> ring
  map_smul' c u := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases k with _ | _ | k <;> simp <;> ring

/-- `R`-dependent potential operator `V_Ne(R)` on `ℓ²(ℕ, ℂ)` acting on modes `0, 1` via
`sphereBlochHam R` and vanishing on modes `k ≥ 2`. -/
noncomputable def ell2PotentialVNe (R : EuclideanSpace ℝ (Fin 2)) :
    ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  (ell2PotentialVNeLM R).toPMap ⊤

/-- Full unbounded molecular-style Hamiltonian
`H_f(R) = H₀ + V_Ne(R) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)`. -/
noncomputable def ell2MolecularHam (R : EuclideanSpace ℝ (Fin 2)) :
    ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  ell2KineticPlusEE + ell2PotentialVNe R

/-- Eigenenergies `λ₀ = 1, λ₁ = -1, λ_k = (k + 1)² (k ≥ 2)` of `ell2MolecularHam`. -/
noncomputable def ell2BlochEigenval (k : ℕ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then 1 else if k = 1 then -1 else (k + 1 : ℝ) ^ 2

private lemma ell2KineticPlusEE_isFormalAdjoint :
    ell2KineticPlusEE.IsFormalAdjoint ell2KineticPlusEE := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  have hval (w : ell2KineticPlusEE.domain) (k : ℕ) :
      ell2KineticPlusEE w k = if k < 2 then 0 else ((k + 1 : ℝ) ^ 2 : ℂ) * w.1 k := rfl
  simp only [RCLike.inner_apply]
  change v.1 k * star (ell2KineticPlusEE u k) = (ell2KineticPlusEE v k) * star (u.1 k)
  rw [hval u k, hval v k]
  by_cases hk : k < 2
  · simp [hk]
  · simp only [hk, ↓reduceIte, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
    ring

private lemma ell2PotentialVNe_isFormalAdjoint (R : EuclideanSpace ℝ (Fin 2)) :
    (ell2PotentialVNe R).IsFormalAdjoint (ell2PotentialVNe R) := by
  intro u v
  have hH : (sphereBlochHam R).IsHermitian := by
    rw [sphereBlochHam_def]; exact TauCeti.isHermitian_pauli _
  have hij (a b : Fin 2) : star (sphereBlochHam R a b) = sphereBlochHam R b a := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH b) a
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs1 : Summable (fun k : ℕ ↦ ⟪(ell2PotentialVNe R u) k, v.1 k⟫_ℂ) :=
    lp.summable_inner (ell2PotentialVNe R u) v.1
  have hs2 : Summable (fun k : ℕ ↦ ⟪u.1 k, (ell2PotentialVNe R v) k⟫_ℂ) :=
    lp.summable_inner u.1 (ell2PotentialVNe R v)
  rw [← hs1.sum_add_tsum_nat_add 2, ← hs2.sum_add_tsum_nat_add 2]
  have hp2 (w : (ell2PotentialVNe R).domain) (k : ℕ) : ell2PotentialVNe R w (k + 2) = 0 := by
    change (ell2PotentialVNeLM R w.1) (k + 2) = 0; simp [ell2PotentialVNeLM]
  have htail1 : (∑' k : ℕ, ⟪(ell2PotentialVNe R u) (k + 2), v.1 (k + 2)⟫_ℂ) = 0 := by
    simp_rw [hp2, inner_zero_left, tsum_zero]
  have htail2 : (∑' k : ℕ, ⟪u.1 (k + 2), (ell2PotentialVNe R v) (k + 2)⟫_ℂ) = 0 := by
    simp_rw [hp2, inner_zero_right, tsum_zero]
  rw [htail1, htail2, add_zero, add_zero]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    RCLike.inner_apply]
  change v.1 0 * star (ell2PotentialVNe R u 0) + v.1 1 * star (ell2PotentialVNe R u 1) =
    (ell2PotentialVNe R v 0) * star (u.1 0) + (ell2PotentialVNe R v 1) * star (u.1 1)
  have hp0 (w : (ell2PotentialVNe R).domain) :
      ell2PotentialVNe R w 0 = sphereBlochHam R 0 0 * w.1 0 + sphereBlochHam R 0 1 * w.1 1 := rfl
  have hp1 (w : (ell2PotentialVNe R).domain) :
      ell2PotentialVNe R w 1 = sphereBlochHam R 1 0 * w.1 0 + sphereBlochHam R 1 1 * w.1 1 := rfl
  rw [hp0 u, hp1 u, hp0 v, hp1 v]
  simp only [star_add, star_mul, hij]; ring

/-- **Concrete Infinite-Dimensional Section 6 Witness (`ℓ²(ℕ, ℂ)` with Unbounded `H₀ + V_Ne(R)`)**:
Demonstrates that all Section 6 hypotheses hold simultaneously on the infinite-dimensional Hilbert
space `ℓ²(ℕ, ℂ)` with unbounded symmetric operator
`H_f(R) = H₀ + V_Ne(R) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)`,
non-degenerate eigenvalues `λ₀ = 1`, `λ₁ = -1`, `λ_k = (k + 1)² (k ≥ 2)`, nonzero geometric tensor
`𝒱₀₀ = 𝒱₁₁ = 1/4`, `𝒱₀₁ = i/4`, and nonzero Berry curvature `F₀₁ = i/2` at `R₀ = (π / 2, 0)`. -/
theorem ell2Bloch_qgt_witness :
    let R₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 2, 0]
    (∀ R, (ell2MolecularHam R).IsFormalAdjoint (ell2MolecularHam R)) ∧
    (∀ k : ℕ, ∃ u : ℓ²(ℕ, ℂ), ∃ hu : u ∈ (ell2KineticPlusEE).domain, ‖u‖ = 1 ∧
      ‖ell2KineticPlusEE ⟨u, hu⟩‖ = (k + 3 : ℝ) ^ 2) ∧
    (∀ R, Orthonormal ℂ (fun k ↦ ell2BlochEigenstate k R)) ∧
    (∀ k R, ContDiffAt ℝ 2 (ell2BlochEigenstate k) R) ∧
    (∀ k R, ∃ hx : ell2BlochEigenstate k R ∈ (ell2MolecularHam R).domain,
      ell2MolecularHam R ⟨ell2BlochEigenstate k R, hx⟩ =
        (ell2BlochEigenval k R : ℂ) • ell2BlochEigenstate k R) ∧
    (∀ m n R, m ≠ n → ell2BlochEigenval m R ≠ ell2BlochEigenval n R) ∧
    quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam ell2BlochEigenval
      0 0 0 R₀ = 1 / 4 ∧
    quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam ell2BlochEigenval
      0 1 1 R₀ = 1 / 4 ∧
    quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam ell2BlochEigenval
      0 0 1 R₀ = I / 4 ∧
    berryCurvatureFromConn (hilbertBerryConnection (ell2BlochEigenstate 0)) 0 1 R₀ = I / 2 ∧
    hilbertGeomScalarPotential 1 (ell2BlochEigenstate 0) R₀ = 1 / 2 := by
  intro R₀
  have h_symm : ∀ R, (ell2MolecularHam R).IsFormalAdjoint (ell2MolecularHam R) := fun R ↦
    linearPMap_add_isFormalAdjoint ell2KineticPlusEE_isFormalAdjoint
      (ell2PotentialVNe_isFormalAdjoint R)
  have h_unbdd : ∀ k : ℕ, ∃ u : ℓ²(ℕ, ℂ), ∃ hu : u ∈ (ell2KineticPlusEE).domain, ‖u‖ = 1 ∧
      ‖ell2KineticPlusEE ⟨u, hu⟩‖ = (k + 3 : ℝ) ^ 2 := by
    intro k
    have hdom_s : lp.single 2 (k + 2) (1 : ℂ) ∈ (ell2KineticPlusEE).domain := by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine (summable_nat_add_iff (k + 3)).mp (summable_zero.congr fun m ↦ ?_)
      have hm : m + (k + 3) ≠ k + 2 := by omega
      simp [lp.single_apply, hm]
    refine ⟨lp.single 2 (k + 2) (1 : ℂ), hdom_s, ?_, ?_⟩
    · rw [lp.norm_single (p := 2) (by norm_num), norm_one]
    · have hu_eq : ell2KineticPlusEE ⟨lp.single 2 (k + 2) (1 : ℂ), hdom_s⟩ =
          (((k + 3 : ℝ) ^ 2 : ℂ)) • lp.single 2 (k + 2) (1 : ℂ) := by
        ext m
        simp only [ell2KineticPlusEE, LinearPMap.mk_apply, LinearMap.coe_mk, AddHom.coe_mk,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases hm : m = k + 2
        · subst hm
          have hnk : ¬ (k + 2 < 2) := by omega
          simp [hnk]; ring
        · by_cases hm2 : m < 2 <;> simp [hm2, hm]
      rw [hu_eq, norm_smul, lp.norm_single (p := 2) (by norm_num), norm_one, mul_one, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h_orth : ∀ R, Orthonormal ℂ (fun k ↦ ell2BlochEigenstate k R) :=
    fun R ↦ (ell2BlochBasis R).orthonormal
  have he_formula (k : ℕ) (R : EuclideanSpace ℝ (Fin 2)) :
      ell2BlochEigenstate k R =
        if k = 0 then (Real.cos (R 0 / 2) : ℂ) • lp.single 2 0 (1 : ℂ) +
          (Complex.exp (I * (R 1 : ℂ)) * (Real.sin (R 0 / 2) : ℂ)) • lp.single 2 1 (1 : ℂ)
        else if k = 1 then -(Real.sin (R 0 / 2) : ℂ) • lp.single 2 0 (1 : ℂ) +
          (Complex.exp (I * (R 1 : ℂ)) * (Real.cos (R 0 / 2) : ℂ)) • lp.single 2 1 (1 : ℂ)
        else lp.single 2 k (1 : ℂ) := by
    ext m
    have hrepr : ell2BlochEigenstate k R = (ell2BlochUnitary R) (lp.single 2 k (1 : ℂ)) := by
      rw [ell2BlochEigenstate, ← (ell2BlochBasis R).repr_symm_single k, ell2BlochBasis]; rfl
    rw [hrepr]
    rcases k with _ | _ | k <;> rcases m with _ | _ | m <;>
      simp [ell2BlochUnitary, ell2UnitaryApply, lp_add_apply, lp_neg_apply, lp_smul_apply,
        lp.single_apply]
  have h_e_cd : ∀ k R, ContDiffAt ℝ 2 (ell2BlochEigenstate k) R := by
    intro k R
    have heq : ell2BlochEigenstate k = fun x ↦
        if k = 0 then (Real.cos (x 0 / 2) : ℂ) • lp.single 2 0 (1 : ℂ) +
          (Complex.exp (I * (x 1 : ℂ)) * (Real.sin (x 0 / 2) : ℂ)) • lp.single 2 1 (1 : ℂ)
        else if k = 1 then -(Real.sin (x 0 / 2) : ℂ) • lp.single 2 0 (1 : ℂ) +
          (Complex.exp (I * (x 1 : ℂ)) * (Real.cos (x 0 / 2) : ℂ)) • lp.single 2 1 (1 : ℂ)
        else lp.single 2 k (1 : ℂ) := funext (he_formula k)
    rw [heq]
    have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hcos : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (x 0 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (h0.div_const 2))
    have hsin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sin (x 0 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (h0.div_const 2))
    have hexp : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (I * (x 1 : ℂ))) :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1))
    rcases k with _ | _ | k
    · exact ((hcos.smul contDiff_const).add ((hexp.mul hsin).smul contDiff_const)).contDiffAt
    · exact (((hsin.neg).smul contDiff_const).add
        ((hexp.mul hcos).smul contDiff_const)).contDiffAt
    · exact contDiffAt_const
  have h_dom : ∀ k R, ell2BlochEigenstate k R ∈ (ell2MolecularHam R).domain := by
    intro k R
    refine ⟨?_, trivial⟩
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (summable_nat_add_iff (k + 2)).mp (summable_zero.congr fun m ↦ ?_)
    have hm2 : ¬ (m + (k + 2) < 2) := by omega
    have hm_ne : m + (k + 2) ≠ k := by omega
    rw [he_formula k R]
    rcases k with _ | _ | k
    · simp [hm2, lp_add_apply, lp_smul_apply, lp.single_apply]
    · simp [hm2, lp_add_apply, lp_neg_apply, lp_smul_apply, lp.single_apply]
    · simp [hm2, lp.single_apply, hm_ne]
  have h_eig : ∀ k R, ∃ hx : ell2BlochEigenstate k R ∈ (ell2MolecularHam R).domain,
      ell2MolecularHam R ⟨ell2BlochEigenstate k R, hx⟩ =
        (ell2BlochEigenval k R : ℂ) • ell2BlochEigenstate k R := by
    intro k R
    refine ⟨h_dom k R, ?_⟩
    ext m
    have h00 : sphereBlochHam R 0 0 = (Real.cos (R 0) : ℂ) := by
      simp [sphereBlochHam_def, TauCeti.pauli_apply]
    have h01 : sphereBlochHam R 0 1 =
        (Real.sin (R 0) : ℂ) * Complex.exp (-I * (R 1 : ℂ)) := by
      simp only [sphereBlochHam_def, TauCeti.pauli_apply, sphereBlochUnitVec_apply_zero,
        sphereBlochUnitVec_apply_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_mul]
      rw [show -I * (R 1 : ℂ) = ((-(R 1) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have h10 : sphereBlochHam R 1 0 =
        (Real.sin (R 0) : ℂ) * Complex.exp (I * (R 1 : ℂ)) := by
      simp only [sphereBlochHam_def, TauCeti.pauli_apply, sphereBlochUnitVec_apply_zero,
        sphereBlochUnitVec_apply_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_mul]
      rw [show I * (R 1 : ℂ) = ((R 1 : ℝ) : ℂ) * I by ring, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have h11 : sphereBlochHam R 1 1 = -(Real.cos (R 0) : ℂ) := by
      simp [sphereBlochHam_def, TauCeti.pauli_apply]
    have hexp_inv : Complex.exp (-I * (R 1 : ℂ)) * Complex.exp (I * (R 1 : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hcc : (Real.cos (R 0) : ℂ) * (Real.cos (R 0 / 2) : ℂ) +
        (Real.sin (R 0) : ℂ) * (Real.sin (R 0 / 2) : ℂ) = (Real.cos (R 0 / 2) : ℂ) := by
      exact_mod_cast by
        have := Real.cos_sub (R 0) (R 0 / 2)
        rw [show R 0 - R 0 / 2 = R 0 / 2 by ring] at this; linarith
    have hsc : (Real.sin (R 0) : ℂ) * (Real.cos (R 0 / 2) : ℂ) -
        (Real.cos (R 0) : ℂ) * (Real.sin (R 0 / 2) : ℂ) = (Real.sin (R 0 / 2) : ℂ) := by
      exact_mod_cast by
        have := Real.sin_sub (R 0) (R 0 / 2)
        rw [show R 0 - R 0 / 2 = R 0 / 2 by ring] at this; linarith
    have happly : ell2MolecularHam R ⟨ell2BlochEigenstate k R, h_dom k R⟩ =
        ell2KineticPlusEE ⟨ell2BlochEigenstate k R, (h_dom k R).1⟩ +
          ell2PotentialVNe R ⟨ell2BlochEigenstate k R, trivial⟩ := rfl
    rw [happly, lp.coeFn_add, Pi.add_apply]
    have hK_m : ell2KineticPlusEE ⟨ell2BlochEigenstate k R, (h_dom k R).1⟩ m =
        if m < 2 then 0 else ((m + 1 : ℝ) ^ 2 : ℂ) * ell2BlochEigenstate k R m := rfl
    have hV_m : ell2PotentialVNe R ⟨ell2BlochEigenstate k R, trivial⟩ m =
        if m = 0 then sphereBlochHam R 0 0 * ell2BlochEigenstate k R 0 +
            sphereBlochHam R 0 1 * ell2BlochEigenstate k R 1
        else if m = 1 then sphereBlochHam R 1 0 * ell2BlochEigenstate k R 0 +
            sphereBlochHam R 1 1 * ell2BlochEigenstate k R 1
        else 0 := rfl
    rw [hK_m, hV_m, he_formula k R]
    have hlt0 : (0 : ℕ) < 2 := by omega
    have hlt1 : (0 + 1 : ℕ) < 2 := by omega
    have hne10 : (0 + 1 : ℕ) ≠ 0 := by omega
    have h1eq : (0 + 1 : ℕ) = 1 := rfl
    rcases k with _ | _ | k
    · rcases m with _ | _ | m
      · simp only [hlt0, ↓reduceIte, lp_add_apply, lp_smul_apply, lp.single_apply,
          Pi.single_apply, one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero, zero_add,
          ell2BlochEigenval, Complex.ofReal_one, one_mul]
        rw [h00, h01]
        linear_combination (Real.sin (R 0) : ℂ) * (Real.sin (R 0 / 2) : ℂ) * hexp_inv + hcc
      · simp only [hlt1, hne10, h1eq, ↓reduceIte, lp_add_apply, lp_smul_apply, lp.single_apply,
          Pi.single_apply, zero_ne_one, mul_one, mul_zero, add_zero, zero_add,
          ell2BlochEigenval, Complex.ofReal_one, one_mul]
        rw [h10, h11]
        linear_combination Complex.exp (I * (R 1 : ℂ)) * hsc
      · have hm2 : ¬ (m + 1 + 1 < 2) := by omega
        have hm0 : m + 1 + 1 ≠ 0 := by omega
        have hm1 : m + 1 + 1 ≠ 1 := by omega
        simp only [hm2, hm0, hm1, ↓reduceIte, lp_add_apply, lp_smul_apply,
          lp.single_apply, Pi.single_apply, mul_zero, add_zero]
    · rcases m with _ | _ | m
      · simp only [hlt0, hne10, h1eq, ↓reduceIte, lp_add_apply, lp_smul_apply, lp.single_apply,
          Pi.single_apply, zero_ne_one, mul_one, mul_zero, add_zero, zero_add,
          ell2BlochEigenval, Complex.ofReal_neg, Complex.ofReal_one]
        rw [h00, h01]
        linear_combination (Real.sin (R 0) : ℂ) * (Real.cos (R 0 / 2) : ℂ) * hexp_inv + hsc
      · simp only [hlt1, hne10, h1eq, ↓reduceIte, lp_add_apply, lp_smul_apply, lp.single_apply,
          Pi.single_apply, zero_ne_one, mul_one, mul_zero, add_zero, zero_add,
          ell2BlochEigenval, Complex.ofReal_neg, Complex.ofReal_one]
        rw [h10, h11]
        linear_combination -(Complex.exp (I * (R 1 : ℂ)) * hcc)
      · have hm2 : ¬ (m + 1 + 1 < 2) := by omega
        have hm0 : m + 1 + 1 ≠ 0 := by omega
        have hm1 : m + 1 + 1 ≠ 1 := by omega
        simp only [hm2, hm0, hm1, hne10, h1eq, ↓reduceIte, lp_add_apply,
          lp_smul_apply, lp.single_apply, Pi.single_apply, mul_zero, add_zero]
    · have hk0 : k + 1 + 1 ≠ 0 := by omega
      have hk1 : k + 1 + 1 ≠ 1 := by omega
      rcases m with _ | _ | m
      · simp only [hlt0, hk0, hk1, hk0.symm, hk1.symm, ↓reduceIte, lp_smul_apply, lp.single_apply,
          Pi.single_apply, mul_zero, add_zero]
      · simp only [hlt1, hk0, hk1, hk0.symm, hk1.symm, hne10, h1eq, ↓reduceIte, lp_smul_apply,
          lp.single_apply, Pi.single_apply, mul_zero, add_zero]
      · have hm2 : ¬ (m + 1 + 1 < 2) := by omega
        have hm0 : m + 1 + 1 ≠ 0 := by omega
        have hm1 : m + 1 + 1 ≠ 1 := by omega
        by_cases hmk : m = k
        · subst hmk
          simp only [hm2, hm0, hm1, ↓reduceIte, lp_smul_apply, lp.single_apply, Pi.single_apply,
            ell2BlochEigenval, mul_one, add_zero]
          push_cast; ring
        · have hmk' : m + 1 + 1 ≠ k + 1 + 1 := by omega
          simp only [hm2, hm0, hm1, hk0, hk1, hmk', ↓reduceIte, lp_smul_apply,
            lp.single_apply, Pi.single_apply, mul_zero, add_zero]
  have h_nondeg : ∀ m n R, m ≠ n → ell2BlochEigenval m R ≠ ell2BlochEigenval n R := by
    intro m n R hmn
    have hev0 : ell2BlochEigenval 0 R = 1 := rfl
    have hev1 : ell2BlochEigenval 1 R = -1 := rfl
    have hev (j : ℕ) : ell2BlochEigenval (j + 2) R = ((j + 3 : ℝ) ^ 2) := by
      have hj0 : j + 2 ≠ 0 := by omega
      have hj1 : j + 2 ≠ 1 := by omega
      simp only [ell2BlochEigenval, hj0, hj1, ↓reduceIte]
      push_cast; ring
    rcases m with _ | _ | m <;> rcases n with _ | _ | n
    · exact absurd rfl hmn
    · rw [hev0, hev1]; norm_num
    · rw [hev0, hev]; intro hsq; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    · rw [hev1, hev0]; norm_num
    · exact absurd rfl hmn
    · rw [hev1, hev]; intro hsq; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    · rw [hev, hev0]; intro hsq; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    · rw [hev, hev1]; intro hsq; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    · rw [hev, hev]; intro hsq
      have hpos1 : (0 : ℝ) ≤ (m : ℝ) + 3 := by positivity
      have hpos2 : (0 : ℝ) ≤ (n : ℝ) + 3 := by positivity
      have heq : (m : ℝ) + 3 = (n : ℝ) + 3 := (sq_eq_sq₀ hpos1 hpos2).mp hsq
      have hmn_nat : m = n := Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
      subst hmn_nat; exact hmn rfl
  have hH_diff_all : ∀ k, DifferentiableAt ℝ (fun x ↦ pmapApply (ell2MolecularHam x)
      (ell2BlochEigenstate k R₀)) R₀ := by
    intro k
    have heq : (fun x ↦ pmapApply (ell2MolecularHam x) (ell2BlochEigenstate k R₀)) =
        fun x ↦ ell2KineticPlusEE ⟨ell2BlochEigenstate k R₀, (h_dom k R₀).1⟩ +
          pmapApply (ell2PotentialVNe x) (ell2BlochEigenstate k R₀) := by
      ext x
      have hx_dom : ell2BlochEigenstate k R₀ ∈ (ell2MolecularHam x).domain :=
        ⟨(h_dom k R₀).1, trivial⟩
      rw [pmapApply_of_mem hx_dom]
      dsimp only [ell2MolecularHam]
      rw [LinearPMap.add_apply, pmapApply_of_mem (show ell2BlochEigenstate k R₀ ∈
        (ell2PotentialVNe x).domain from trivial)]
    rw [heq]
    refine (differentiableAt_const _).add ?_
    have hV_eq : (fun x ↦ pmapApply (ell2PotentialVNe x) (ell2BlochEigenstate k R₀)) =
        fun x ↦ (sphereBlochHam x 0 0 * ell2BlochEigenstate k R₀ 0 +
            sphereBlochHam x 0 1 * ell2BlochEigenstate k R₀ 1) • lp.single 2 0 (1 : ℂ) +
          (sphereBlochHam x 1 0 * ell2BlochEigenstate k R₀ 0 +
            sphereBlochHam x 1 1 * ell2BlochEigenstate k R₀ 1) • lp.single 2 1 (1 : ℂ) := by
      ext x m
      rw [pmapApply_of_mem (show ell2BlochEigenstate k R₀ ∈ (ell2PotentialVNe x).domain
        from trivial)]
      change (ell2PotentialVNeLM x (ell2BlochEigenstate k R₀)) m = _
      rcases m with _ | _ | m <;> simp [ell2PotentialVNeLM, lp_add_apply, lp_smul_apply,
        lp.single_apply]
    rw [hV_eq]
    have hH_d (a b : Fin 2) : DifferentiableAt ℝ (fun x ↦ sphereBlochHam x a b) R₀ :=
      (sphereBloch_qgt_witness.2.1 R₀ a b).differentiableAt (by simp)
    exact ((((hH_d 0 0).mul_const _).add ((hH_d 0 1).mul_const _)).smul_const _).add
      ((((hH_d 1 0).mul_const _).add ((hH_d 1 1).mul_const _)).smul_const _)
  have hqgt (i j : Fin 2) :
      quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam ell2BlochEigenval
        0 i j R₀ =
      hilbertFubiniStudyHerm (ell2BlochEigenstate 0 R₀)
        (partialDeriv i (ell2BlochEigenstate 0) R₀)
        (partialDeriv j (ell2BlochEigenstate 0) R₀) :=
    (quantumGeometricTensorHilbert_eq_fubiniStudyHerm (ell2BlochBasis R₀) (fun _ ↦ rfl) 0
      (Filter.Eventually.of_forall h_symm) ((h_e_cd 0 R₀).differentiableAt (by simp))
      (Filter.Eventually.of_forall (h_eig 0)) (fun m ↦ h_eig m R₀)
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ ⟨(h_dom m R₀).1, trivial⟩)
      hH_diff_all (fun m hm ↦ h_nondeg m 0 R₀ hm) i j).2.symm
  have h_pd_e0 (i : Fin 2) : partialDeriv i (ell2BlochEigenstate 0) R₀ =
      if i = 0 then (-(1 / 2 : ℝ) * Real.sin (Real.pi / 4) : ℂ) • lp.single 2 0 (1 : ℂ) +
        ((1 / 2 : ℝ) * Real.cos (Real.pi / 4) : ℂ) • lp.single 2 1 (1 : ℂ)
      else (I * (Real.sin (Real.pi / 4) : ℂ)) • lp.single 2 1 (1 : ℂ) := by
    have heq : ell2BlochEigenstate 0 = fun x ↦
        (Real.cos (x 0 / 2) : ℂ) • lp.single 2 0 (1 : ℂ) +
          (Complex.exp (I * (x 1 : ℂ)) * (Real.sin (x 0 / 2) : ℂ)) • lp.single 2 1 (1 : ℂ) := by
      ext x m; simp [he_formula 0 x]
    rw [heq]
    let e0_0 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
    let e0_1 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)
    have hproj0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) R₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hproj1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) R₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hcos_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (x 0 / 2) : ℂ))
        (((-(Real.sin (R₀ 0 / 2)) * (1 / 2) : ℝ) : ℂ) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) R₀ := by
      have h1 := ((Real.hasDerivAt_cos (R₀ 0 / 2)).comp (R₀ 0)
        ((hasDerivAt_id (R₀ 0)).div_const 2)).hasFDerivAt.comp R₀ hproj0
      rw [show (((-(Real.sin (R₀ 0 / 2)) * (1 / 2) : ℝ) : ℂ) •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) =
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ
            (-Real.sin (R₀ 0 / 2) * (1 / 2))).comp (EuclideanSpace.proj (𝕜 := ℝ) 0))) from by
        ext v; change _ * (v 0 : ℂ) = ((v 0 * (-Real.sin (R₀ 0 / 2) * (1 / 2)) : ℝ) : ℂ)
        rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by ring)]
      exact Complex.ofRealCLM.hasFDerivAt.comp R₀ h1
    have hsin_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sin (x 0 / 2) : ℂ))
        (((Real.cos (R₀ 0 / 2) * (1 / 2) : ℝ) : ℂ) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) R₀ := by
      have h1 := ((Real.hasDerivAt_sin (R₀ 0 / 2)).comp (R₀ 0)
        ((hasDerivAt_id (R₀ 0)).div_const 2)).hasFDerivAt.comp R₀ hproj0
      rw [show (((Real.cos (R₀ 0 / 2) * (1 / 2) : ℝ) : ℂ) •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) =
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ
            (Real.cos (R₀ 0 / 2) * (1 / 2))).comp (EuclideanSpace.proj (𝕜 := ℝ) 0))) from by
        ext v; change _ * (v 0 : ℂ) = ((v 0 * (Real.cos (R₀ 0 / 2) * (1 / 2)) : ℝ) : ℂ)
        rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (by ring)]
      exact Complex.ofRealCLM.hasFDerivAt.comp R₀ h1
    have hexp_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (I * (x 1 : ℂ)))
        (I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) R₀ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I (R₀ 1) := by
        simpa using (hasDerivAt_id (R₀ 1) |>.ofReal_comp).const_mul I
      have h1 := (Complex.hasDerivAt_exp (I * (R₀ 1 : ℂ))).scomp (R₀ 1) hlin
      have h2 := h1.hasFDerivAt.comp R₀ hproj1
      have hr1 : R₀ 1 = 0 := by simp [R₀]
      rw [hr1] at h2
      rw [show (I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) =
          ((ContinuousLinearMap.toSpanSingleton ℝ
            (I • Complex.exp (I * ((0 : ℝ) : ℂ)))).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) from by
        ext v; change I * (v 1 : ℂ) = (v 1 : ℝ) • (I • Complex.exp (I * ((0 : ℝ) : ℂ)))
        rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, smul_eq_mul, mul_one,
          Complex.real_smul, mul_comm]]
      exact h2
    have hprod_d := hexp_d.mul hsin_d
    have htotal := (hcos_d.smul_const e0_0).add (hprod_d.smul_const e0_1)
    have htotal_eq :
        ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (y 0 / 2) : ℂ) • e0_0) +
          fun y : EuclideanSpace ℝ (Fin 2) ↦
            ((fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (I * (x 1 : ℂ))) *
              fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sin (x 0 / 2) : ℂ)) y • e0_1) =
        fun x ↦ (Real.cos (x 0 / 2) : ℂ) • lp.single 2 0 (1 : ℂ) +
          (Complex.exp (I * (x 1 : ℂ)) * (Real.sin (x 0 / 2) : ℂ)) • lp.single 2 1 (1 : ℂ) :=
      rfl
    rw [partialDeriv_def, ← htotal_eq, htotal.fderiv]
    have hr0 : R₀ 0 / 2 = Real.pi / 4 := by simp [R₀]; ring
    have hr1 : R₀ 1 = 0 := by simp [R₀]
    have hpb00 : EuclideanSpace.proj (𝕜 := ℝ) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
      rw [PiLp.proj_apply, EuclideanSpace.basisFun_apply]; simp
    have hpb10 : EuclideanSpace.proj (𝕜 := ℝ) 1 (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by
      rw [PiLp.proj_apply, EuclideanSpace.basisFun_apply]; simp
    have hpb01 : EuclideanSpace.proj (𝕜 := ℝ) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
      rw [PiLp.proj_apply, EuclideanSpace.basisFun_apply]; simp
    have hpb11 : EuclideanSpace.proj (𝕜 := ℝ) 1 (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by
      rw [PiLp.proj_apply, EuclideanSpace.basisFun_apply]; simp
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.comp_apply, hpb00, hpb10, hr0, hr1, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, Complex.ofRealCLM_apply]
      congr 1
      · congr 1; simp [smul_eq_mul]; ring
      · congr 1; simp [smul_eq_mul]; ring
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply, hpb01,
        hpb11, hr0, hr1, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Complex.ofRealCLM_apply, Complex.ofReal_one, smul_eq_mul, mul_one, zero_smul,
        zero_add, e0_0, e0_1]
      rw [mul_comm]
  have he0_at_R0 : ell2BlochEigenstate 0 R₀ =
      (Real.cos (Real.pi / 4) : ℂ) • lp.single 2 0 (1 : ℂ) +
        (Real.sin (Real.pi / 4) : ℂ) • lp.single 2 1 (1 : ℂ) := by
    rw [he_formula 0 R₀]
    have hr0 : R₀ 0 / 2 = Real.pi / 4 := by simp [R₀]; ring
    have hr1 : R₀ 1 = 0 := by simp [R₀]
    simp [hr0, hr1]
  have hc : (Real.cos (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    exact_mod_cast by rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : (Real.sin (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    exact_mod_cast by rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsc : (Real.sin (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) = 1 / 2 := by
    exact_mod_cast by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      have : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2) ^ 2 / 4 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : (Real.sin (Real.pi / 4) : ℂ) ^ 4 = 1 / 4 := by
    rw [show (Real.sin (Real.pi / 4) : ℂ) ^ 4 = ((Real.sin (Real.pi / 4) : ℂ) ^ 2) ^ 2 by ring,
      hs]; norm_num
  have hin_00 : ⟪(lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)), lp.single 2 0 1⟫_ℂ = 1 := by
    rw [lp.inner_single_left]; simp [lp.single_apply]
  have hin_11 : ⟪(lp.single 2 1 (1 : ℂ) : ℓ²(ℕ, ℂ)), lp.single 2 1 1⟫_ℂ = 1 := by
    rw [lp.inner_single_left]; simp [lp.single_apply]
  have hin_01 : ⟪(lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)), lp.single 2 1 1⟫_ℂ = 0 := by
    rw [lp.inner_single_left]; simp [lp.single_apply]
  have hin_10 : ⟪(lp.single 2 1 (1 : ℂ) : ℓ²(ℕ, ℂ)), lp.single 2 0 1⟫_ℂ = 0 := by
    rw [lp.inner_single_left]; simp [lp.single_apply]
  have h00 : quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam
      ell2BlochEigenval 0 0 0 R₀ = 1 / 4 := by
    rw [hqgt 0 0, hilbertFubiniStudyHerm_def, he0_at_R0, h_pd_e0 0]
    simp only [↓reduceIte, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hin_00, hin_11, hin_01, hin_10, mul_one, mul_zero, add_zero, zero_add, map_neg, map_mul,
      map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination (hc + hs) / 4
  have h11 : quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam
      ell2BlochEigenval 0 1 1 R₀ = 1 / 4 := by
    rw [hqgt 1 1, hilbertFubiniStudyHerm_def, he0_at_R0, h_pd_e0 1]
    simp only [one_ne_zero, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hin_11, hin_01, hin_10, mul_one, mul_zero, zero_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hi2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination hs - hs4 +
      ((Real.sin (Real.pi / 4) : ℂ) ^ 4 - (Real.sin (Real.pi / 4) : ℂ) ^ 2) * hi2
  have h01 : quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam
      ell2BlochEigenval 0 0 1 R₀ = I / 4 := by
    rw [hqgt 0 1, hilbertFubiniStudyHerm_def, he0_at_R0, h_pd_e0 0, h_pd_e0 1]
    simp only [↓reduceIte, one_ne_zero, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hin_00, hin_11, hin_01, hin_10, mul_one, mul_zero, add_zero, zero_add,
      map_neg, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (I / 2) * hsc
  have h_berry :
      berryCurvatureFromConn (hilbertBerryConnection (ell2BlochEigenstate 0)) 0 1 R₀ = I / 2 := by
    have hb := (quantumGeometricTensorHilbert_imag_part_eq_berryCurvature
      (ell2BlochBasis R₀) (fun _ ↦ rfl) 0 (Filter.Eventually.of_forall h_symm)
      (Filter.Eventually.of_forall fun x ↦ (h_orth x).1 0) (h_e_cd 0 R₀)
      (Filter.Eventually.of_forall (h_eig 0)) (fun m ↦ h_eig m R₀)
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ ⟨(h_dom m R₀).1, trivial⟩)
      hH_diff_all (fun m hm ↦ h_nondeg m 0 R₀ hm) 0 1).2
    have h10 : quantumGeometricTensorHilbert ell2BlochEigenstate ell2MolecularHam
        ell2BlochEigenval 0 1 0 R₀ = -(I / 4) := by
      have h := congrArg star (quantumGeometricTensorHilbert_conj_symm ell2BlochEigenstate
        ell2BlochEigenval 0 (Filter.Eventually.of_forall h_symm)
        (fun m ↦ Filter.Eventually.of_forall fun x ↦ ⟨(h_dom m R₀).1, trivial⟩)
        hH_diff_all 0 1)
      rw [star_star, h01] at h; rw [h]; simp; ring
    rw [hb, h01, h10]; ring
  have h_geom : hilbertGeomScalarPotential 1 (ell2BlochEigenstate 0) R₀ = 1 / 2 := by
    have hcon := ((quantumGeometricTensorHilbert_real_part_posSemidef_and_contraction
      (ell2BlochBasis R₀) (fun _ ↦ rfl) 0 (Filter.Eventually.of_forall h_symm)
      ((h_e_cd 0 R₀).differentiableAt (by simp))
      (Filter.Eventually.of_forall (h_eig 0)) (fun m ↦ h_eig m R₀)
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ ⟨(h_dom m R₀).1, trivial⟩)
      hH_diff_all (fun m hm ↦ h_nondeg m 0 R₀ hm)).2.2 zero_le_one).1
    rw [← hcon]
    simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.isValue,
      one_mul, zero_ne_one, zero_mul, add_zero, one_ne_zero, zero_add, h00, h11]
    norm_num
  exact ⟨h_symm, h_unbdd, h_orth, h_e_cd, h_eig, h_nondeg, h00, h11, h01, h_berry, h_geom⟩

end HilbertQuantumGeometricTensor

end Papers.arxiv_2208_03001
