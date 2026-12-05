module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, R. Gallego
   Torrome, S. Gavasso, J. M. Isidro, "On the cosmological constant as a quantum operator",
   arXiv:2207.14611 (v1), https://arxiv.org/abs/2207.14611v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14611.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Madelung Transform, Fluid Correspondence, and Poisson Equation

This module formalizes Section 2 of *On the cosmological constant as a quantum operator*
(`arXiv:2207.14611v1`) under standard Lean axioms:

* Born-rule density identity `‖Ψ(t, x)‖^2 = exp(2 S(t, x))` and nonvanishing of the Madelung
  wavefunction.
* Exact time-derivative and spatial-Laplacian formulas for `Ψ = exp(S + i I / ℏ)`.
* Equivalence between the time-dependent Schrödinger equation for `Ψ` and the coupled continuity
  and quantum Hamilton--Jacobi system for `(ρ, v, S, I)`.
* Derivation of the pressure-force and barotropic Euler fluid equations from the quantum
  Hamilton--Jacobi equation via Schwarz symmetry of mixed partials and Hessian symmetry.
* Irrotationality (`curl F = 0`) and Poisson equation (`Δ U = Λ`) for `F = -∇ V / M`, `U = V / M`,
  and `Λ = -div F`.
* Concrete non-constant wavepacket and quadratic-potential non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2207_14611.normSq_madelungWavefunction`,
  `Papers.arxiv_2207_14611.madelungWavefunction_ne_zero`: Born density and nonvanishing.
* `Papers.arxiv_2207_14611.contDiffAt_madelungWavefunction`,
  `Papers.arxiv_2207_14611.hasDerivAt_madelungWavefunction`,
  `Papers.arxiv_2207_14611.laplacian_madelungWavefunction`: regularity and derivatives.
* `Papers.arxiv_2207_14611.schrodinger_iff_madelung_system`: Schrödinger vs. continuity + QHJ.
* `Papers.arxiv_2207_14611.euler_of_quantumHamiltonJacobi`,
  `Papers.arxiv_2207_14611.eulerFluid_of_quantumHamiltonJacobi_barotropic`,
  `Papers.arxiv_2207_14611.madelung_correspondence`: Euler fluid correspondence.
* `Papers.arxiv_2207_14611.force_curl_zero_and_poisson`: irrotational force and Poisson PDE.
* `Papers.arxiv_2207_14611.nonvacuity_harmonic_wavepacket`,
  `Papers.arxiv_2207_14611.nonvacuity_plane_wave`,
  `Papers.arxiv_2207_14611.nonvacuity_poisson_quadratic`: joint satisfiability witnesses.

## Source correspondence

* `main.tex` (compiled lines 44--86):
  - Eq.: continuity and Euler fluid equations.
  - Eq.: Madelung polar decomposition `madelungWavefunction`.
  - Eq.: `madelung_correspondence`, `schrodinger_iff_madelung_system`,
    `euler_of_quantumHamiltonJacobi`, `eulerFluid_of_quantumHamiltonJacobi_barotropic`.
  - Eqs.,,:
    `force_curl_zero_and_poisson`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_14611

open IncompressibleNavierStokes InnerProductSpace Filter
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Local Differential Calculus Helpers -/

section LocalCalculus

private lemma finrank_vec3 : Module.finrank ℝ Vec3 = 3 :=
  finrank_euclideanSpace_fin

private lemma gradient_const_smul_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x := by
  have hf : (fun y ↦ c * f y) = c • f := rfl
  rw [hf, TauCeti.gradient_const_smul, conj_trivial]

private lemma pointwiseDiv_gradient_eq (φ : Vec3 → ℝ) (x : Vec3) :
    TauCeti.PDE.pointwiseDiv (∇ φ) x = Δ φ x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

private lemma pointwiseDiv_neg_eq (w : Vec3 → Vec3) (x : Vec3) :
    TauCeti.PDE.pointwiseDiv (-w) x = -TauCeti.PDE.pointwiseDiv w x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_neg]
  simp [map_neg]

private lemma vecCurl_neg_eq (w : Vec3 → Vec3) (x : Vec3) :
    vecCurl (-w) x = -vecCurl w x := by
  ext m
  rw [vecCurl_apply, PiLp.neg_apply, vecCurl_apply]
  change fderiv ℝ (-(fun y ↦ w y (curlIndexPair m).2)) x _ -
      fderiv ℝ (-(fun y ↦ w y (curlIndexPair m).1)) x _ = _
  rw [fderiv_neg, fderiv_neg]
  simp only [neg_apply]
  ring

private lemma pointwiseDiv_smul_eq {φ : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • u y) x =
      ⟪∇ φ x, u x⟫_ℝ + φ x * TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_smul hφ hu,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_smulRight, map_add, map_smul, smul_eq_mul,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, inner_gradient_left]
  ring

private lemma vecCurl_gradient_eq_zero_of_contDiffAt {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) : vecCurl (∇ φ) x = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := hφ.isSymmSndFDerivAt (by simp)
  ext m
  rw [vecCurl_apply, PiLp.zero_apply]
  have hcoord : ∀ y i, ∇ φ y i = fderiv ℝ φ y (EuclideanSpace.single i 1) := fun y i ↦ by
    have hi : ∇ φ y i = ⟪∇ φ y, EuclideanSpace.single i 1⟫_ℝ := by
      rw [PiLp.inner_apply]; simp
    rw [hi, inner_gradient_left]
  simp_rw [hcoord]
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp [hs (EuclideanSpace.single (curlIndexPair m).2 1)
    (EuclideanSpace.single (curlIndexPair m).1 1)]

private lemma differentiableAt_laplacian_of_contDiffAt {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 3 φ x) : DifferentiableAt ℝ (Δ φ) x := by
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ φ) x := hφ.fderiv_right (m := 2) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) x := h2.fderiv_right (m := 1) (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x := h1.differentiableAt one_ne_zero
  have hΔ : Δ φ = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ φ) :=
    funext (TauCeti.laplacian_eq_traceL φ)
  rw [hΔ]
  exact TauCeti.traceL.differentiableAt.comp x hd

private lemma gradient_norm_sq_gradient_at {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (fun y ↦ ‖∇ φ y‖ ^ 2) x ∧
      ∇ (fun y ↦ ‖∇ φ y‖ ^ 2) x = (2 : ℝ) • fderiv ℝ (∇ φ) x (∇ φ x) := by
  have hgrad_cd : ContDiffAt ℝ 1 (∇ φ) x := hφ.gradient_right (m := 1) le_rfl
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) x := hgrad_cd.differentiableAt one_ne_zero
  have hnsq : HasFDerivAt (fun y ↦ ‖∇ φ y‖ ^ 2)
      (2 • (innerSL ℝ (∇ φ x)).comp (fderiv ℝ (∇ φ) x)) x :=
    hgrad_diff.hasFDerivAt.norm_sq
  have hφ_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hφ_nhds hgrad_diff.hasFDerivAt
  refine ⟨hnsq.differentiableAt, ext_inner_right ℝ fun v ↦ ?_⟩
  rw [inner_gradient_left, hnsq.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, real_inner_smul_left]
  congr 1
  exact (hsym (∇ φ x) v).symm

private lemma deriv_gradient_eq_gradient_deriv_at {I : ℝ × Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hI : ContDiffAt ℝ 2 I (t, x)) :
    DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ I (s, y)) x) t ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ I (s, y)) t) x ∧
      deriv (fun s ↦ ∇ (fun y ↦ I (s, y)) x) t =
        ∇ (fun y ↦ deriv (fun s ↦ I (s, y)) t) x := by
  have hI_nhds : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ I z :=
    (hI.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have hI1 : ContDiffAt ℝ 1 (fderiv ℝ I) (t, x) := hI.fderiv_right (m := 1) (by norm_num)
  have hfI : DifferentiableAt ℝ (fderiv ℝ I) (t, x) := hI1.differentiableAt one_ne_zero
  have hsym := hI.isSymmSndFDerivAt (by simp)
  have h_fst_eq : (fun s ↦ ∇ (fun y ↦ I (s, y)) x) =ᶠ[𝓝 t]
      fun s ↦ (toDual ℝ Vec3).symm
        ((fderiv ℝ I (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, x)) t :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hI_nhds] with s hs
    have hcomp : HasFDerivAt (fun y : Vec3 ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ Vec3) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have hfd : fderiv ℝ (fun y ↦ I (s, y)) x =
        (fderiv ℝ I (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3) :=
      (hs.hasFDerivAt.comp x hcomp).fderiv
    rw [gradient, hfd]
  let compInr : (ℝ × Vec3 →L[ℝ] ℝ) →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Vec3 (ℝ × Vec3) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Vec3)
  let L_toDual : (Vec3 →L[ℝ] ℝ) →L[ℝ] Vec3 :=
    (toDual ℝ Vec3).symm.toLinearIsometry.toContinuousLinearMap
  have h_s_diff : DifferentiableAt ℝ
      (fun s ↦ L_toDual (compInr (fderiv ℝ I (s, x)))) t := by
    have hs_pair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
      differentiableAt_id.prodMk (differentiableAt_const x)
    exact (L_toDual.comp compInr).differentiableAt.comp t (hfI.comp t hs_pair)
  have ht_diff : DifferentiableAt ℝ (fun s ↦ ∇ (fun y ↦ I (s, y)) x) t :=
    h_s_diff.congr_of_eventuallyEq h_fst_eq
  have h_snd_eq : (fun y ↦ deriv (fun s ↦ I (s, y)) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ I (t, y) ((1 : ℝ), (0 : Vec3)) := by
    have hcont : ContinuousAt (fun y : Vec3 ↦ (t, y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually hI_nhds] with y hy
    have hcomp : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Vec3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hy.hasFDerivAt.comp_hasDerivAt t hcomp).deriv
  have hy_pair : DifferentiableAt ℝ (fun y : Vec3 ↦ (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  have h_y_fderiv_diff : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ I (t, y) ((1 : ℝ), (0 : Vec3))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).differentiableAt).comp x
      (hfI.comp x hy_pair)
  have hx_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ I (s, y)) t) x :=
    h_y_fderiv_diff.congr_of_eventuallyEq h_snd_eq
  refine ⟨ht_diff, hx_diff, ext_inner_right ℝ fun v ↦ ?_⟩
  have hL : deriv (fun s ↦ ⟪∇ (fun y ↦ I (s, y)) x, v⟫_ℝ) t =
      ⟪deriv (fun s ↦ ∇ (fun y ↦ I (s, y)) x) t, v⟫_ℝ := by
    have h := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t ht_diff.hasDerivAt).deriv
    simpa [Function.comp_def, real_inner_comm] using h
  rw [← hL]
  have h_inner_eq : (fun s ↦ ⟪∇ (fun y ↦ I (s, y)) x, v⟫_ℝ) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ I (s, x) ((0 : ℝ), v) := by
    filter_upwards [h_fst_eq] with s hs
    rw [hs, toDual_symm_apply]
    rfl
  rw [h_inner_eq.deriv_eq]
  have hs_pair : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hL_eval : HasDerivAt (fun s ↦ fderiv ℝ I (s, x) ((0 : ℝ), v))
      (fderiv ℝ (fderiv ℝ I) (t, x) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), v)) t := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).hasFDerivAt.comp (t, x)
      hfI.hasFDerivAt).comp_hasDerivAt t hs_pair
    simpa [Function.comp_def] using hcomp
  rw [hL_eval.deriv, hsym ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), v)]
  rw [inner_gradient_left, h_snd_eq.fderiv_eq]
  have hy_pair' : HasFDerivAt (fun y : Vec3 ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ Vec3) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hR_eval : HasFDerivAt (fun y ↦ fderiv ℝ I (t, y) ((1 : ℝ), (0 : Vec3)))
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).comp
        (fderiv ℝ (fderiv ℝ I) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp (t, x)
      hfI.hasFDerivAt).comp x hy_pair'
  rw [hR_eval.fderiv]
  rfl

end LocalCalculus

/-! ### Madelung Polar Wavefunction: Born Density, Temporal Derivative, and Laplacian -/

section WavefunctionCalculus

/-- Born-rule probability density identity
$\|\Psi(t, x)\|^2 = \rho(t, x) = \exp(2 S(t, x))$. -/
theorem normSq_madelungWavefunction (ℏ : ℝ) (S I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    ‖madelungWavefunction ℏ S I t x‖ ^ 2 = madelungDensity S t x := by
  rw [madelungWavefunction_apply, madelungDensity_apply, Complex.norm_exp]
  simp [← Real.exp_nat_mul]

/-- The Madelung polar wavefunction $\Psi(t, x) = \exp(S + \mathrm{i} I / \hbar)$ is
everywhere nonvanishing. -/
theorem madelungWavefunction_ne_zero (ℏ : ℝ) (S I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungWavefunction ℏ S I t x ≠ 0 := by
  rw [madelungWavefunction_apply]
  exact Complex.exp_ne_zero _

/-- Spatial $C^n$-regularity of the Madelung wavefunction from spatial $C^n$-regularity of
the log-amplitude $S$ and action $I$. -/
theorem contDiffAt_madelungWavefunction {n : WithTop ℕ∞} {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    {S I : ℝ × Vec3 → ℝ} {t : ℝ} {x : Vec3} (hS : ContDiffAt ℝ n (fun y ↦ S (t, y)) x)
    (hI : ContDiffAt ℝ n (fun y ↦ I (t, y)) x) :
    ContDiffAt ℝ n (madelungWavefunction ℏ S I t) x := by
  have heq : madelungWavefunction ℏ S I t =
      fun y ↦ Complex.exp (Complex.ofRealCLM (S (t, y)) +
        Complex.I * Complex.ofRealCLM (I (t, y) / ℏ)) := by
    funext y; simp [madelungWavefunction_apply]
  rw [heq]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hS).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (hI.div contDiffAt_const hℏ)))).cexp

/-- Exact temporal derivative of the Madelung wavefunction:
$\partial_t \Psi = (\partial_t S + \mathrm{i}\,\partial_t I / \hbar)\,\Psi$. -/
theorem hasDerivAt_madelungWavefunction {ℏ : ℝ} (hℏ : ℏ ≠ 0) {S I : ℝ × Vec3 → ℝ}
    {t : ℝ} {x : Vec3} (hS : DifferentiableAt ℝ (fun s ↦ S (s, x)) t)
    (hI : DifferentiableAt ℝ (fun s ↦ I (s, x)) t) :
    HasDerivAt (fun s ↦ madelungWavefunction ℏ S I s x)
      ((((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) +
          Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ)) *
        madelungWavefunction ℏ S I t x) t := by
  have h1 : HasDerivAt (fun s ↦ (S (s, x) : ℂ))
      ((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) t :=
    hS.hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun s ↦ Complex.I * ((I (s, x) / ℏ : ℝ) : ℂ))
      (Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ)) t := by
    have hd := (hI.hasDerivAt.div (hasDerivAt_const t ℏ) hℏ).ofReal_comp.const_mul Complex.I
    have heq : (deriv (fun s ↦ I (s, x)) t * ℏ - I (t, x) * 0) / ℏ ^ 2 =
        deriv (fun s ↦ I (s, x)) t / ℏ := by
      simp only [mul_zero, sub_zero]
      field_simp [hℏ]
    rw [heq] at hd
    exact hd
  have hcexp := (h1.add h2).cexp
  dsimp only [Pi.add_apply] at hcexp
  have hfn : (fun s ↦ Complex.exp ((S (s, x) : ℂ) + Complex.I * ((I (s, x) / ℏ : ℝ) : ℂ))) =
      fun s ↦ madelungWavefunction ℏ S I s x :=
    funext fun s ↦ (madelungWavefunction_apply ℏ S I s x).symm
  rw [hfn, mul_comm] at hcexp
  rwa [madelungWavefunction_apply]

private lemma laplacian_const_mul_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : ℝ) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  change Δ (c • f) x = c * Δ f x
  rw [laplacian_smul c hf, smul_eq_mul]

/-- Exact spatial Laplacian identity for the Madelung polar wavefunction:
$\Delta \Psi = \bigl(\|\nabla S\|^2 - \hbar^{-2}\|\nabla I\|^2 + \Delta S
  + \mathrm{i}\,\hbar^{-1}(2\langle\nabla S, \nabla I\rangle + \Delta I)\bigr)\,\Psi$. -/
theorem laplacian_madelungWavefunction {ℏ : ℝ} (hℏ : ℏ ≠ 0) {S I : ℝ × Vec3 → ℝ}
    {t : ℝ} {x : Vec3} (hS : ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x)
    (hI : ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x) :
    Δ (madelungWavefunction ℏ S I t) x =
      (((‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 - ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
          Δ (fun y ↦ S (t, y)) x : ℝ) : ℂ) +
        Complex.I * ((ℏ⁻¹ * (2 * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
          Δ (fun y ↦ I (t, y)) x) : ℝ) : ℂ)) * madelungWavefunction ℏ S I t x := by
  let s : Vec3 → ℝ := fun y ↦ S (t, y)
  let θ : Vec3 → ℝ := fun y ↦ ℏ⁻¹ * I (t, y)
  let e_s : Vec3 → ℝ := Real.exp ∘ s
  let c_θ : Vec3 → ℝ := Real.cos ∘ θ
  let s_θ : Vec3 → ℝ := Real.sin ∘ θ
  let f_re : Vec3 → ℝ := fun y ↦ e_s y * c_θ y
  let f_im : Vec3 → ℝ := fun y ↦ e_s y * s_θ y
  have hs : ContDiffAt ℝ 2 s x := hS
  have hθ : ContDiffAt ℝ 2 θ x := (contDiffAt_const.inv hℏ).mul hI
  have hes : ContDiffAt ℝ 2 e_s x := hs.exp
  have hcθ : ContDiffAt ℝ 2 c_θ x := hθ.cos
  have hsθ : ContDiffAt ℝ 2 s_θ x := hθ.sin
  have hre : ContDiffAt ℝ 2 f_re x := hes.mul hcθ
  have him : ContDiffAt ℝ 2 f_im x := hes.mul hsθ
  have hsplit : madelungWavefunction ℏ S I t =
      (fun y ↦ Complex.ofRealCLM (f_re y) + Complex.I • Complex.ofRealCLM (f_im y)) := by
    funext y
    rw [madelungWavefunction_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, div_eq_inv_mul, Complex.exp_add, ← Complex.ofReal_exp,
      mul_comm Complex.I, Complex.exp_eq_exp_re_mul_sin_add_cos]
    simp [Complex.mul_re, Complex.mul_im, s, θ, e_s, c_θ, s_θ, f_re, f_im]
    ring
  have hre_c : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ f_re) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hre
  have him_c : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ f_im) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x him
  have hΔ_split : Δ (madelungWavefunction ℏ S I t) x =
      (Δ f_re x : ℂ) + Complex.I * (Δ f_im x : ℂ) := by
    have him_smul : ContDiffAt ℝ 2 (Complex.I • (Complex.ofRealCLM ∘ f_im)) x :=
      him_c.const_smul Complex.I
    have hsplit' : madelungWavefunction ℏ S I t =
        (Complex.ofRealCLM ∘ f_re) + (Complex.I • (Complex.ofRealCLM ∘ f_im)) := hsplit
    rw [hsplit', hre_c.laplacian_add him_smul, laplacian_smul Complex.I him_c,
      hre.laplacian_CLM_comp_left, him.laplacian_CLM_comp_left]
    simp [smul_eq_mul]
  have hΔ_es : Δ e_s x = Real.exp (s x) * (‖∇ s x‖ ^ 2 + Δ s x) := by
    have hcomp := (Real.contDiff_exp.contDiffAt (x := s x)).laplacian_comp hs
    have hd1 : deriv Real.exp (s x) = Real.exp (s x) := by simp [Real.deriv_exp]
    have hd2 : deriv (deriv Real.exp) (s x) = Real.exp (s x) := by simp [Real.deriv_exp]
    rw [hcomp, hd1, hd2]; ring
  have hΔ_cθ : Δ c_θ x = -(Real.cos (θ x) * ‖∇ θ x‖ ^ 2 + Real.sin (θ x) * Δ θ x) := by
    have hcomp := (Real.contDiff_cos.contDiffAt (x := θ x)).laplacian_comp hθ
    have hd1 : deriv Real.cos (θ x) = -Real.sin (θ x) := Real.deriv_cos
    have hd2 : deriv (deriv Real.cos) (θ x) = -Real.cos (θ x) := by
      have hfn : deriv Real.cos = -Real.sin := funext fun _ ↦ Real.deriv_cos
      rw [hfn, deriv.neg, Real.deriv_sin]
    rw [hcomp, hd1, hd2]; ring
  have hΔ_sθ : Δ s_θ x = -(Real.sin (θ x) * ‖∇ θ x‖ ^ 2) + Real.cos (θ x) * Δ θ x := by
    have hcomp := (Real.contDiff_sin.contDiffAt (x := θ x)).laplacian_comp hθ
    have hd1 : deriv Real.sin (θ x) = Real.cos (θ x) := by simp [Real.deriv_sin]
    have hd2 : deriv (deriv Real.sin) (θ x) = -Real.sin (θ x) := by
      rw [Real.deriv_sin, Real.deriv_cos]
    rw [hcomp, hd1, hd2]; ring
  have h_s_grad : HasGradientAt s (∇ s x) x :=
    (hs.differentiableAt (by norm_num)).hasGradientAt
  have h_θ_grad : HasGradientAt θ (∇ θ x) x :=
    (hθ.differentiableAt (by norm_num)).hasGradientAt
  have hgrad_es : ∇ e_s x = Real.exp (s x) • ∇ s x :=
    ((Real.hasDerivAt_exp (s x)).comp_hasGradientAt h_s_grad).gradient
  have hgrad_cθ : ∇ c_θ x = (-Real.sin (θ x)) • ∇ θ x :=
    ((Real.hasDerivAt_cos (θ x)).comp_hasGradientAt h_θ_grad).gradient
  have hgrad_sθ : ∇ s_θ x = Real.cos (θ x) • ∇ θ x :=
    ((Real.hasDerivAt_sin (θ x)).comp_hasGradientAt h_θ_grad).gradient
  have hgrad_θ : ∇ θ x = ℏ⁻¹ • ∇ (fun y ↦ I (t, y)) x :=
    gradient_const_smul_real ℏ⁻¹ (fun y ↦ I (t, y)) x
  have hΔ_θ : Δ θ x = ℏ⁻¹ * Δ (fun y ↦ I (t, y)) x :=
    laplacian_const_mul_real ℏ⁻¹ hI
  have hΔ_re : Δ f_re x =
      Real.exp (s x) * Real.cos (θ x) *
        (‖∇ s x‖ ^ 2 - ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 + Δ s x) -
      Real.exp (s x) * Real.sin (θ x) *
        (ℏ⁻¹ * (2 * ⟪∇ s x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x)) := by
    rw [show f_re = fun y ↦ e_s y * c_θ y from rfl, hes.laplacian_fun_mul hcθ,
      hΔ_es, hΔ_cθ, hgrad_es, hgrad_cθ, real_inner_smul_left, real_inner_smul_right,
      hgrad_θ, hΔ_θ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    simp only [e_s, c_θ, Function.comp_apply]
    ring
  have hΔ_im : Δ f_im x =
      Real.exp (s x) * Real.sin (θ x) *
        (‖∇ s x‖ ^ 2 - ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 + Δ s x) +
      Real.exp (s x) * Real.cos (θ x) *
        (ℏ⁻¹ * (2 * ⟪∇ s x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x)) := by
    rw [show f_im = fun y ↦ e_s y * s_θ y from rfl, hes.laplacian_fun_mul hsθ,
      hΔ_es, hΔ_sθ, hgrad_es, hgrad_sθ, real_inner_smul_left, real_inner_smul_right,
      hgrad_θ, hΔ_θ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    simp only [e_s, s_θ, Function.comp_apply]
    ring
  have hΨ : madelungWavefunction ℏ S I t x =
      (Real.exp (s x) : ℂ) * ((Real.cos (θ x) : ℂ) + (Real.sin (θ x) : ℂ) * Complex.I) := by
    rw [madelungWavefunction_apply, div_eq_inv_mul, Complex.exp_add, ← Complex.ofReal_exp,
      mul_comm Complex.I, Complex.exp_eq_exp_re_mul_sin_add_cos]
    simp [s, θ]
  rw [hΔ_split, hΨ]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hΔ_re]
    dsimp only [s]
    ring
  · simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hΔ_im]
    dsimp only [s]
    ring

end WavefunctionCalculus

/-! ### Schrödinger–Continuity–Quantum Hamilton--Jacobi Equivalence -/

section MadelungEquivalence

private lemma madelung_continuity_pointwise_iff (M : ℝ) {S I : ℝ × Vec3 → ℝ}
    {t : ℝ} {x : Vec3} (hS_t : DifferentiableAt ℝ (fun s ↦ S (s, x)) t)
    (hS_x : ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x)
    (hI_x : ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x) :
    (DifferentiableAt ℝ (fun s ↦ madelungDensity S s x) t ∧
      DifferentiableAt ℝ (fun y ↦ madelungDensity S t y • madelungVelocity M I t y) x ∧
      deriv (fun s ↦ madelungDensity S s x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ madelungDensity S t y • madelungVelocity M I t y) x =
          0) ↔
      deriv (fun s ↦ S (s, x)) t +
        M⁻¹ * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
        (2 * M)⁻¹ * Δ (fun y ↦ I (t, y)) x = 0 := by
  have hρ_t : HasDerivAt (fun s ↦ madelungDensity S s x)
      (2 * madelungDensity S t x * deriv (fun s ↦ S (s, x)) t) t := by
    have hfun : (fun s ↦ madelungDensity S s x) = fun s ↦ Real.exp (2 * S (s, x)) :=
      funext fun s ↦ madelungDensity_apply S s x
    rw [hfun]
    convert (hS_t.hasDerivAt.const_mul 2).exp using 1
    rw [madelungDensity_apply]; ring
  have hS_xd : DifferentiableAt ℝ (fun y ↦ S (t, y)) x := hS_x.differentiableAt (by norm_num)
  have hρ_x : DifferentiableAt ℝ (fun y ↦ madelungDensity S t y) x := by
    have hfun : (fun y ↦ madelungDensity S t y) = fun y ↦ Real.exp (2 * S (t, y)) :=
      funext fun y ↦ madelungDensity_apply S t y
    rw [hfun]
    exact (hS_xd.const_mul 2).exp
  have hv_x : DifferentiableAt ℝ (fun y ↦ madelungVelocity M I t y) x := by
    have hfun : (fun y ↦ madelungVelocity M I t y) =
        fun y ↦ M⁻¹ • ∇ (fun z ↦ I (t, z)) y :=
      funext fun y ↦ madelungVelocity_apply M I t y
    rw [hfun]
    exact ((hI_x.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).const_smul M⁻¹
  have hgrad_ρ : ∇ (fun y ↦ madelungDensity S t y) x =
      (2 * madelungDensity S t x) • ∇ (fun y ↦ S (t, y)) x := by
    have hfun : (fun y ↦ madelungDensity S t y) = fun y ↦ Real.exp (2 * S (t, y)) :=
      funext fun y ↦ madelungDensity_apply S t y
    rw [hfun]
    have hg : HasGradientAt (fun y ↦ 2 * S (t, y)) ((2 : ℝ) • ∇ (fun y ↦ S (t, y)) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd := (hS_xd.hasFDerivAt).const_mul 2
      simpa [smul_eq_mul, toDual_gradient] using hfd
    have hfn : (fun y ↦ Real.exp (2 * S (t, y))) = Real.exp ∘ fun y ↦ 2 * S (t, y) := rfl
    have hce := (Real.hasDerivAt_exp (2 * S (t, x))).comp_hasGradientAt
      (g := fun y ↦ 2 * S (t, y)) hg
    rw [hfn, hce.gradient, madelungDensity_apply, smul_smul, mul_comm]
  have hdiv_v : TauCeti.PDE.pointwiseDiv (fun y ↦ madelungVelocity M I t y) x =
      M⁻¹ * Δ (fun y ↦ I (t, y)) x := by
    have hfun : (fun y ↦ madelungVelocity M I t y) =
        fun y ↦ M⁻¹ • ∇ (fun z ↦ I (t, z)) y :=
      funext fun y ↦ madelungVelocity_apply M I t y
    have hg0 : ∇ (fun _ : Vec3 ↦ M⁻¹) x = 0 := by simp [gradient]
    rw [hfun, pointwiseDiv_smul_eq (differentiableAt_const M⁻¹)
      ((hI_x.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero),
      hg0, inner_zero_left, zero_add, pointwiseDiv_gradient_eq]
  have hdiv_ρv : TauCeti.PDE.pointwiseDiv
      (fun y ↦ madelungDensity S t y • madelungVelocity M I t y) x =
      2 * madelungDensity S t x *
        (M⁻¹ * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
          (2 * M)⁻¹ * Δ (fun y ↦ I (t, y)) x) := by
    rw [pointwiseDiv_smul_eq hρ_x hv_x, hgrad_ρ, hdiv_v, madelungVelocity_apply,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hpos : (0 : ℝ) < 2 * madelungDensity S t x := by
    linarith [madelungDensity_pos S t x]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hρ_t.differentiableAt, hρ_x.smul hv_x, ?_⟩⟩
  · have heq := h.2.2
    rw [hρ_t.deriv, hdiv_ρv] at heq
    have hfac : 2 * madelungDensity S t x * (deriv (fun s ↦ S (s, x)) t +
        (M⁻¹ * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
          (2 * M)⁻¹ * Δ (fun y ↦ I (t, y)) x)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · linarith
  · rw [hρ_t.deriv, hdiv_ρv]
    linear_combination 2 * madelungDensity S t x * h

/-- Pointwise-in-spacetime equivalence between the nonrelativistic Schrödinger equation for
$\Psi = \exp(S + \mathrm{i} I / \hbar)$ and the Madelung fluid continuity equation coupled to the
quantum Hamilton--Jacobi equation. -/
theorem schrodinger_iff_madelung_system {ℏ M : ℝ} (hℏ : ℏ ≠ 0) (hM : M ≠ 0)
    {T : Set ℝ} {Ω : Set Vec3} {S I V : ℝ × Vec3 → ℝ}
    (hS_t : ∀ t ∈ T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ S (s, x)) t)
    (hI_t : ∀ t ∈ T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ I (s, x)) t)
    (hS_x : ∀ t ∈ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x)
    (hI_x : ∀ t ∈ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x) :
    IsSchrodingerSolutionOn ℏ M T Ω (fun z ↦ madelungWavefunction ℏ S I z.1 z.2) V ↔
      IsContinuitySolutionOn T Ω (fun z ↦ madelungDensity S z.1 z.2)
        (fun z ↦ madelungVelocity M I z.1 z.2) ∧
      IsQuantumHamiltonJacobiOn ℏ M T Ω S I V := by
  rw [isSchrodingerSolutionOn_iff, isContinuitySolutionOn_iff, isQuantumHamiltonJacobiOn_iff]
  constructor
  · intro hsch
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
    · have hΨ := hsch t ht x hx
      have hderiv := (hasDerivAt_madelungWavefunction hℏ (hS_t t ht x hx) (hI_t t ht x hx)).deriv
      have hlap := laplacian_madelungWavefunction hℏ (hS_x t ht x hx) (hI_x t ht x hx)
      have heq := hΨ.2.2
      rw [hderiv, hlap] at heq
      have hne : madelungWavefunction ℏ S I t x ≠ 0 := madelungWavefunction_ne_zero ℏ S I t x
      have hcoeff :
          Complex.I * (ℏ : ℂ) * (((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) +
            Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ)) =
          (-((ℏ ^ 2 / (2 * M) : ℝ) : ℂ)) *
            (((‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 -
                ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
                Δ (fun y ↦ S (t, y)) x : ℝ) : ℂ) +
              Complex.I * ((ℏ⁻¹ * (2 * ⟪∇ (fun y ↦ S (t, y)) x,
                ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x) : ℝ) : ℂ)) +
            (V (t, x) : ℂ) := by
        apply mul_right_cancel₀ hne
        linear_combination heq
      have him := congr_arg Complex.im hcoeff
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.add_re, Complex.neg_im, Complex.neg_re] at him
      have him' : ℏ * deriv (fun s ↦ S (s, x)) t =
          -(ℏ * (M⁻¹ * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
            (2 * M)⁻¹ * Δ (fun y ↦ I (t, y)) x)) := by
        have him2 : ℏ * deriv (fun s ↦ S (s, x)) t =
            -(ℏ ^ 2 / (2 * M)) * (ℏ⁻¹ * (2 * ⟪∇ (fun y ↦ S (t, y)) x,
              ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x)) := by
          linear_combination him
        rw [him2]
        field_simp [hℏ, hM]
      have hcont : deriv (fun s ↦ S (s, x)) t +
          M⁻¹ * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
          (2 * M)⁻¹ * Δ (fun y ↦ I (t, y)) x = 0 := by
        apply mul_left_cancel₀ hℏ
        linarith
      exact (madelung_continuity_pointwise_iff M (hS_t t ht x hx) (hS_x t ht x hx)
        (hI_x t ht x hx)).mpr hcont
    · have hΨ := hsch t ht x hx
      have hderiv := (hasDerivAt_madelungWavefunction hℏ (hS_t t ht x hx) (hI_t t ht x hx)).deriv
      have hlap := laplacian_madelungWavefunction hℏ (hS_x t ht x hx) (hI_x t ht x hx)
      have heq := hΨ.2.2
      rw [hderiv, hlap] at heq
      have hne : madelungWavefunction ℏ S I t x ≠ 0 := madelungWavefunction_ne_zero ℏ S I t x
      have hcoeff :
          Complex.I * (ℏ : ℂ) * (((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) +
            Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ)) =
          (-((ℏ ^ 2 / (2 * M) : ℝ) : ℂ)) *
            (((‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 -
                ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
                Δ (fun y ↦ S (t, y)) x : ℝ) : ℂ) +
              Complex.I * ((ℏ⁻¹ * (2 * ⟪∇ (fun y ↦ S (t, y)) x,
                ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x) : ℝ) : ℂ)) +
            (V (t, x) : ℂ) := by
        apply mul_right_cancel₀ hne
        linear_combination heq
      have hre := congr_arg Complex.re hcoeff
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im] at hre
      have hre' : -deriv (fun s ↦ I (s, x)) t =
          (2 * M)⁻¹ * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
            quantumPotential ℏ M S t x + V (t, x) := by
        rw [quantumPotential_apply]
        calc -deriv (fun s ↦ I (s, x)) t
            = -(ℏ * (deriv (fun s ↦ I (s, x)) t / ℏ)) := by field_simp [hℏ]
          _ = _ := by
            have hre2 : -(ℏ * (deriv (fun s ↦ I (s, x)) t / ℏ)) =
                -(ℏ ^ 2 / (2 * M)) * (‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 -
                  ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
                  Δ (fun y ↦ S (t, y)) x) + V (t, x) := by
              linear_combination hre
            rw [hre2]
            field_simp [hℏ, hM]
            ring
      refine ⟨hI_t t ht x hx, hI_x t ht x hx, hS_x t ht x hx, by linarith⟩
  · rintro ⟨hcont, hqhj⟩ t ht x hx
    have hderiv_hd := hasDerivAt_madelungWavefunction hℏ (hS_t t ht x hx) (hI_t t ht x hx)
    have hcd := contDiffAt_madelungWavefunction hℏ (hS_x t ht x hx) (hI_x t ht x hx)
    refine ⟨hderiv_hd.differentiableAt, hcd, ?_⟩
    rw [hderiv_hd.deriv, laplacian_madelungWavefunction hℏ (hS_x t ht x hx) (hI_x t ht x hx)]
    have hcont_pt := (madelung_continuity_pointwise_iff M (hS_t t ht x hx) (hS_x t ht x hx)
      (hI_x t ht x hx)).mp (hcont t ht x hx)
    have hqhj_pt := (hqhj t ht x hx).2.2.2
    rw [quantumPotential_apply] at hqhj_pt
    have hre : -deriv (fun s ↦ I (s, x)) t =
        -(ℏ ^ 2 / (2 * M)) * (‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 -
          ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 + Δ (fun y ↦ S (t, y)) x) + V (t, x) := by
      have h1 : -(ℏ ^ 2 / (2 * M)) * (-(ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2)) =
          (2 * M)⁻¹ * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 := by
        field_simp [hℏ, hM]
      linarith
    have him : ℏ * deriv (fun s ↦ S (s, x)) t =
        -(ℏ ^ 2 / (2 * M)) * (ℏ⁻¹ * (2 * ⟪∇ (fun y ↦ S (t, y)) x,
          ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x)) := by
      calc ℏ * deriv (fun s ↦ S (s, x)) t
          = -(ℏ * (M⁻¹ * ⟪∇ (fun y ↦ S (t, y)) x, ∇ (fun y ↦ I (t, y)) x⟫_ℝ +
              (2 * M)⁻¹ * Δ (fun y ↦ I (t, y)) x)) := by
            linear_combination ℏ * hcont_pt
        _ = _ := by field_simp [hℏ, hM]
    have hcoeff :
        Complex.I * (ℏ : ℂ) * (((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) +
          Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ)) =
        (-((ℏ ^ 2 / (2 * M) : ℝ) : ℂ)) *
          (((‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 -
              ℏ⁻¹ ^ 2 * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
              Δ (fun y ↦ S (t, y)) x : ℝ) : ℂ) +
            Complex.I * ((ℏ⁻¹ * (2 * ⟪∇ (fun y ↦ S (t, y)) x,
              ∇ (fun y ↦ I (t, y)) x⟫_ℝ + Δ (fun y ↦ I (t, y)) x) : ℝ) : ℂ)) +
          (V (t, x) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
        trans -(ℏ * (deriv (fun s ↦ I (s, x)) t / ℏ))
        · ring
        · rw [mul_div_cancel₀ _ hℏ]
          linear_combination hre
      · simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_im, Complex.add_re, Complex.neg_im, Complex.neg_re]
        linear_combination him
    calc Complex.I * (ℏ : ℂ) * ((((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) +
          Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ)) *
            madelungWavefunction ℏ S I t x)
        = (Complex.I * (ℏ : ℂ) * (((deriv (fun s ↦ S (s, x)) t : ℝ) : ℂ) +
            Complex.I * ((deriv (fun s ↦ I (s, x)) t / ℏ : ℝ) : ℂ))) *
            madelungWavefunction ℏ S I t x := by ring
      _ = _ := by rw [hcoeff]; ring

end MadelungEquivalence

/-! ### From Quantum Hamilton--Jacobi to the Euler Fluid Equations -/

section QuantumEuler

private lemma differentiableAt_quantumPotential {ℏ M : ℝ} {S : ℝ × Vec3 → ℝ} {t : ℝ}
    {x : Vec3} (hS : ContDiffAt ℝ 3 (fun y ↦ S (t, y)) x) :
    DifferentiableAt ℝ (quantumPotential ℏ M S t) x := by
  have hfun : quantumPotential ℏ M S t =
      fun y ↦ -(ℏ ^ 2 / (2 * M)) *
        (‖∇ (fun z ↦ S (t, z)) y‖ ^ 2 + Δ (fun z ↦ S (t, z)) y) :=
    funext (quantumPotential_apply ℏ M S t)
  rw [hfun]
  have h1 := (gradient_norm_sq_gradient_at (hS.of_le (by norm_num))).1
  have h2 := differentiableAt_laplacian_of_contDiffAt hS
  exact (h1.add h2).const_mul _

/-- Taking the spatial gradient of the quantum Hamilton--Jacobi equation yields the
classical Euler momentum equation with specific pressure acceleration $M^{-1}\nabla Q$ and
external force $\mathbf{F} = -M^{-1}\nabla V$. -/
theorem euler_of_quantumHamiltonJacobi {ℏ M : ℝ} (hM : M ≠ 0)
    {T : Set ℝ} {Ω : Set Vec3} (hT : IsOpen T) (hΩ : IsOpen Ω)
    {S I V : ℝ × Vec3 → ℝ}
    (hI : ContDiffOn ℝ 2 I (T ×ˢ Ω))
    (hS : ∀ t ∈ T, ContDiffOn ℝ 3 (fun y ↦ S (t, y)) Ω)
    (hV : ∀ t ∈ T, DifferentiableOn ℝ (fun y ↦ V (t, y)) Ω)
    (hqhj : IsQuantumHamiltonJacobiOn ℏ M T Ω S I V) :
    IsPressureForceEulerSolutionOn T Ω
      (fun z ↦ madelungVelocity M I z.1 z.2)
      (fun z ↦ M⁻¹ • ∇ (quantumPotential ℏ M S z.1) z.2)
      (fun z ↦ -(M⁻¹ • ∇ (fun y ↦ V (z.1, y)) z.2)) := by
  rw [isPressureForceEulerSolutionOn_iff]
  intro t ht x hx
  have hI_at : ContDiffAt ℝ 2 I (t, x) :=
    hI.contDiffAt ((hT.prod hΩ).mem_nhds ⟨ht, hx⟩)
  have hS_at : ContDiffAt ℝ 3 (fun y ↦ S (t, y)) x :=
    (hS t ht).contDiffAt (hΩ.mem_nhds hx)
  have hI_x_at : ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x :=
    hI_at.comp x ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
  have hV_at : DifferentiableAt ℝ (fun y ↦ V (t, y)) x :=
    (hV t ht).differentiableAt (hΩ.mem_nhds hx)
  obtain ⟨hgradI_t_diff, hdtI_x_diff, hcomm⟩ := deriv_gradient_eq_gradient_deriv_at hI_at
  obtain ⟨hnsq_diff, hgrad_nsq⟩ := gradient_norm_sq_gradient_at hI_x_at
  have hQ_diff : DifferentiableAt ℝ (quantumPotential ℏ M S t) x :=
    differentiableAt_quantumPotential hS_at
  have hv_t_diff : DifferentiableAt ℝ (fun s ↦ madelungVelocity M I s x) t := by
    have hfun : (fun s ↦ madelungVelocity M I s x) =
        fun s ↦ M⁻¹ • ∇ (fun y ↦ I (s, y)) x :=
      funext fun s ↦ madelungVelocity_apply M I s x
    rw [hfun]
    exact hgradI_t_diff.const_smul M⁻¹
  have hv_x_diff : DifferentiableAt ℝ (fun y ↦ madelungVelocity M I t y) x := by
    have hfun : (fun y ↦ madelungVelocity M I t y) =
        fun y ↦ M⁻¹ • ∇ (fun z ↦ I (t, z)) y :=
      funext fun y ↦ madelungVelocity_apply M I t y
    rw [hfun]
    exact ((hI_x_at.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).const_smul M⁻¹
  refine ⟨hv_t_diff, hv_x_diff, ?_⟩
  let f₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ I (s, y)) t
  let f₂ : Vec3 → ℝ := fun y ↦ (2 * M)⁻¹ * ‖∇ (fun z ↦ I (t, z)) y‖ ^ 2
  let f₃ : Vec3 → ℝ := quantumPotential ℏ M S t
  let f₄ : Vec3 → ℝ := fun y ↦ V (t, y)
  have hqhj_nhds : (fun y ↦ f₁ y + f₂ y + f₃ y + f₄ y) =ᶠ[𝓝 x] 0 := by
    rw [isQuantumHamiltonJacobiOn_iff] at hqhj
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (hqhj t ht y hy).2.2.2
  have hgrad_zero : ∇ (fun y ↦ f₁ y + f₂ y + f₃ y + f₄ y) x = 0 := by
    rw [gradient, hqhj_nhds.fderiv_eq]
    simp
  have hsum_grad : ∇ (fun y ↦ f₁ y + f₂ y + f₃ y + f₄ y) x =
      ∇ f₁ x + ∇ f₂ x + ∇ f₃ x + ∇ f₄ x := by
    have hf12 : DifferentiableAt ℝ (f₁ + f₂) x :=
      hdtI_x_diff.add (hnsq_diff.const_mul (2 * M)⁻¹)
    have hf123 : DifferentiableAt ℝ (f₁ + f₂ + f₃) x := hf12.add hQ_diff
    change ∇ ((f₁ + f₂ + f₃) + f₄) x = _
    rw [TauCeti.gradient_add hf123 hV_at, TauCeti.gradient_add hf12 hQ_diff,
      TauCeti.gradient_add hdtI_x_diff (hnsq_diff.const_mul (2 * M)⁻¹)]
  have h_dt_v : deriv (fun s ↦ madelungVelocity M I s x) t = M⁻¹ • ∇ f₁ x := by
    have hfun : (fun s ↦ madelungVelocity M I s x) =
        fun s ↦ (M⁻¹ • ContinuousLinearMap.id ℝ Vec3) (∇ (fun y ↦ I (s, y)) x) :=
      funext fun s ↦ by simp [madelungVelocity_apply]
    rw [hfun]
    have hclm := ((M⁻¹ • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt.comp_hasDerivAt t
      hgradI_t_diff.hasDerivAt).deriv
    rw [Function.comp_def] at hclm
    simpa [hcomm] using hclm
  have h_conv : TauCeti.PDE.directionalConvection (fun y ↦ madelungVelocity M I t y)
      (fun y ↦ madelungVelocity M I t y) x = M⁻¹ • ∇ f₂ x := by
    have hfun : (fun y ↦ madelungVelocity M I t y) =
        M⁻¹ • ∇ (fun z ↦ I (t, z)) :=
      funext fun y ↦ madelungVelocity_apply M I t y
    have hgradI_diff : DifferentiableAt ℝ (∇ (fun z ↦ I (t, z))) x :=
      (hI_x_at.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [TauCeti.PDE.directionalConvection_apply, hfun, madelungVelocity_apply,
      fderiv_const_smul hgradI_diff]
    simp only [smul_apply, map_smul, f₂, gradient_const_smul_real (2 * M)⁻¹, hgrad_nsq,
      smul_smul]
    congr 1
    field_simp [hM]
  have hM_sum := congr_arg (fun w : Vec3 ↦ M⁻¹ • w) hgrad_zero
  rw [smul_zero, hsum_grad, smul_add, smul_add, smul_add] at hM_sum
  rw [h_dt_v, h_conv]
  simp only [sub_neg_eq_add]
  exact hM_sum

/-- When a scalar pressure $p$ satisfies the barotropic compatibility
$\rho^{-1} \nabla p = M^{-1} \nabla Q$ on $T \times \Omega$, the Madelung velocity and density
solve the classical Euler fluid equation with external force $\mathbf{F} = -M^{-1}\nabla V$. -/
theorem eulerFluid_of_quantumHamiltonJacobi_barotropic {ℏ M : ℝ} (hM : M ≠ 0)
    {T : Set ℝ} {Ω : Set Vec3} (hT : IsOpen T) (hΩ : IsOpen Ω)
    {S I V p : ℝ × Vec3 → ℝ}
    (hI : ContDiffOn ℝ 2 I (T ×ˢ Ω))
    (hS : ∀ t ∈ T, ContDiffOn ℝ 3 (fun y ↦ S (t, y)) Ω)
    (hV : ∀ t ∈ T, DifferentiableOn ℝ (fun y ↦ V (t, y)) Ω)
    (hp : ∀ t ∈ T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ p (t, y)) x ∧
      (madelungDensity S t x)⁻¹ • ∇ (fun y ↦ p (t, y)) x =
        M⁻¹ • ∇ (quantumPotential ℏ M S t) x)
    (hqhj : IsQuantumHamiltonJacobiOn ℏ M T Ω S I V) :
    IsEulerFluidSolutionOn T Ω
      (fun z ↦ madelungDensity S z.1 z.2)
      (fun z ↦ madelungVelocity M I z.1 z.2)
      p
      (fun z ↦ -(M⁻¹ • ∇ (fun y ↦ V (z.1, y)) z.2)) := by
  rw [isEulerFluidSolutionOn_iff]
  refine ⟨fun t ht x hx ↦ ⟨(madelungDensity_pos S t x).ne', (hp t ht x hx).1⟩, ?_⟩
  have heul := euler_of_quantumHamiltonJacobi hM hT hΩ hI hS hV hqhj
  rw [isPressureForceEulerSolutionOn_iff] at heul ⊢
  intro t ht x hx
  have ht_pt := heul t ht x hx
  refine ⟨ht_pt.1, ht_pt.2.1, ?_⟩
  have hpeq := (hp t ht x hx).2
  dsimp only
  rw [hpeq]
  exact ht_pt.2.2

/-- Forward Madelung correspondence: any smooth Schrödinger wavefunction
$\Psi = \exp(S + \mathrm{i} I / \hbar)$ induces a solution of the continuity equation, the
quantum Hamilton--Jacobi equation, and the pressure-force Euler fluid equation under the
Madelung fluid--wavefunction dictionary. -/
theorem madelung_correspondence {ℏ M : ℝ} (hℏ : ℏ ≠ 0) (hM : M ≠ 0)
    {T : Set ℝ} {Ω : Set Vec3} (hT : IsOpen T) (hΩ : IsOpen Ω)
    {S I V : ℝ × Vec3 → ℝ}
    (hS_t : ∀ t ∈ T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ S (s, x)) t)
    (hS_x : ∀ t ∈ T, ContDiffOn ℝ 3 (fun y ↦ S (t, y)) Ω)
    (hI : ContDiffOn ℝ 2 I (T ×ˢ Ω))
    (hV : ∀ t ∈ T, DifferentiableOn ℝ (fun y ↦ V (t, y)) Ω)
    (hsch : IsSchrodingerSolutionOn ℏ M T Ω
      (fun z ↦ madelungWavefunction ℏ S I z.1 z.2) V) :
    IsContinuitySolutionOn T Ω
      (fun z ↦ madelungDensity S z.1 z.2)
      (fun z ↦ madelungVelocity M I z.1 z.2) ∧
    IsQuantumHamiltonJacobiOn ℏ M T Ω S I V ∧
    IsPressureForceEulerSolutionOn T Ω
      (fun z ↦ madelungVelocity M I z.1 z.2)
      (fun z ↦ M⁻¹ • ∇ (quantumPotential ℏ M S z.1) z.2)
      (fun z ↦ -(M⁻¹ • ∇ (fun y ↦ V (z.1, y)) z.2)) := by
  have hS_x2 : ∀ t ∈ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x := fun t ht x hx ↦
    ((hS_x t ht).contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num)
  have hI_t : ∀ t ∈ T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ I (s, x)) t := fun t ht x hx ↦
    ((hI.contDiffAt ((hT.prod hΩ).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hI_x : ∀ t ∈ T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x := fun t ht x hx ↦
    (hI.contDiffAt ((hT.prod hΩ).mem_nhds ⟨ht, hx⟩)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨hcont, hqhj⟩ :=
    (schrodinger_iff_madelung_system hℏ hM hS_t hI_t hS_x2 hI_x).mp hsch
  exact ⟨hcont, hqhj, euler_of_quantumHamiltonJacobi hM hT hΩ hI hS_x hV hqhj⟩

end QuantumEuler

/-! ### Irrotational Force Field and Poisson Equation -/

section ForceAndPoisson

/-- For a conservative external force $\mathbf{F} = -M^{-1}\nabla V$ and reduced potential
$U = M^{-1} V$ on an open spatial domain $\Omega \subseteq \mathbb{R}^3$, we have
$\mathbf{F} = -\nabla U$, $\nabla \times \mathbf{F} = 0$ on $\Omega$,
$\nabla \cdot \mathbf{F} = -\Delta U$, and $\Delta U = \Lambda$ with
$\Lambda = -\nabla \cdot \mathbf{F}$. -/
theorem force_curl_zero_and_poisson {M : ℝ} (hM : M ≠ 0) {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {V : Vec3 → ℝ} (hV : ContDiffOn ℝ 2 V Ω) :
    let U : Vec3 → ℝ := fun x ↦ M⁻¹ * V x
    let F : Vec3 → Vec3 := fun x ↦ -(M⁻¹ • ∇ V x)
    let Λ : Vec3 → ℝ := fun x ↦ -TauCeti.PDE.pointwiseDiv F x
    (∀ x, F x = -∇ U x) ∧
    (∀ x ∈ Ω, vecCurl F x = 0) ∧
    (∀ x, TauCeti.PDE.pointwiseDiv F x = -Δ U x) ∧
    IsPoissonEquationOn Ω U Λ := by
  intro U F Λ
  have hF_eq : ∀ x, F x = -∇ U x := fun x ↦ by
    simp only [F, U, gradient_const_smul_real M⁻¹ V x]
  have hU_at : ∀ x ∈ Ω, ContDiffAt ℝ 2 U x := fun x hx ↦
    (contDiffAt_const.inv hM).mul (hV.contDiffAt (hΩ.mem_nhds hx))
  have hcurl : ∀ x ∈ Ω, vecCurl F x = 0 := fun x hx ↦ by
    have hF_fn : F = -∇ U := funext hF_eq
    rw [hF_fn, vecCurl_neg_eq, vecCurl_gradient_eq_zero_of_contDiffAt (hU_at x hx), neg_zero]
  have hdiv : ∀ x, TauCeti.PDE.pointwiseDiv F x = -Δ U x := fun x ↦ by
    have hF_fn : F = -∇ U := funext hF_eq
    rw [hF_fn, pointwiseDiv_neg_eq, pointwiseDiv_gradient_eq]
  have hpois : IsPoissonEquationOn Ω U Λ := by
    rw [isPoissonEquationOn_iff]
    intro x hx
    refine ⟨hU_at x hx, ?_⟩
    simp only [Λ, hdiv x, neg_neg]
  exact ⟨hF_eq, hcurl, hdiv, hpois⟩

end ForceAndPoisson

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-constant 3D harmonic-oscillator ground-state wavepacket witness on
$\mathbb{R} \times \mathbb{R}^3$ jointly satisfying the Schrödinger, continuity, quantum
Hamilton--Jacobi, pressure-force Euler, and barotropic Euler fluid equations. -/
theorem nonvacuity_harmonic_wavepacket (ℏ M a : ℝ) (hℏ : ℏ ≠ 0) (hM : M ≠ 0) :
    let S : ℝ × Vec3 → ℝ := fun z ↦ -(a / 2) * ‖z.2‖ ^ 2
    let I : ℝ × Vec3 → ℝ := fun z ↦ -(3 * ℏ ^ 2 * a / (2 * M)) * z.1
    let V : ℝ × Vec3 → ℝ := fun z ↦ (ℏ ^ 2 * a ^ 2 / (2 * M)) * ‖z.2‖ ^ 2
    let p : ℝ × Vec3 → ℝ := fun z ↦ (ℏ ^ 2 * a / (2 * M ^ 2)) * Real.exp (-a * ‖z.2‖ ^ 2)
    IsSchrodingerSolutionOn ℏ M Set.univ Set.univ
      (fun z ↦ madelungWavefunction ℏ S I z.1 z.2) V ∧
    IsContinuitySolutionOn Set.univ Set.univ
      (fun z ↦ madelungDensity S z.1 z.2)
      (fun z ↦ madelungVelocity M I z.1 z.2) ∧
    IsQuantumHamiltonJacobiOn ℏ M Set.univ Set.univ S I V ∧
    IsPressureForceEulerSolutionOn Set.univ Set.univ
      (fun z ↦ madelungVelocity M I z.1 z.2)
      (fun z ↦ M⁻¹ • ∇ (quantumPotential ℏ M S z.1) z.2)
      (fun z ↦ -(M⁻¹ • ∇ (fun y ↦ V (z.1, y)) z.2)) ∧
    IsEulerFluidSolutionOn Set.univ Set.univ
      (fun z ↦ madelungDensity S z.1 z.2)
      (fun z ↦ madelungVelocity M I z.1 z.2) p
      (fun z ↦ -(M⁻¹ • ∇ (fun y ↦ V (z.1, y)) z.2)) := by
  intro S I V p
  have hS_t : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      DifferentiableAt ℝ (fun s ↦ S (s, x)) t := fun _ _ x _ ↦ by
    dsimp only [S]
    exact differentiableAt_const _
  have hI_t : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      DifferentiableAt ℝ (fun s ↦ I (s, x)) t := fun t _ _ _ ↦
    (differentiableAt_id.const_mul _)
  have hS_cd : ∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ S (t, y)) := fun _ ↦
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hS_x : ∀ t ∈ (Set.univ : Set ℝ), ContDiffOn ℝ 3 (fun y ↦ S (t, y)) Set.univ :=
    fun t _ ↦ (hS_cd t).contDiffOn
  have hS_x2 : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x := fun t _ x _ ↦
    ((hS_cd t).of_le (by norm_num)).contDiffAt
  have hI_cd : ContDiff ℝ 2 I :=
    contDiff_const.mul (contDiff_fst (E := ℝ) (F := Vec3) (𝕜 := ℝ) (n := 2))
  have hI_on : ContDiffOn ℝ 2 I (Set.univ ×ˢ Set.univ) := hI_cd.contDiffOn
  have hI_x2 : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x := fun _ _ x _ ↦ by
    dsimp only [I]
    exact contDiffAt_const
  have hV_diff : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableOn ℝ (fun y ↦ V (t, y)) Set.univ :=
    fun _ _ ↦ ((differentiable_id.norm_sq ℝ).const_mul _).differentiableOn
  have hgradS : ∀ t y, ∇ (fun z ↦ S (t, z)) y = (-a) • y := fun _ y ↦ by
    have hfun : (fun z : Vec3 ↦ S (0, z)) = fun z ↦ (-a) / 2 * ‖z‖ ^ 2 + 0 := by
      funext z; dsimp only [S]; ring
    change ∇ (fun z : Vec3 ↦ S (0, z)) y = (-a) • y
    rw [hfun, TauCeti.gradient_mul_norm_sq_add]
  have hΔS : ∀ t y, Δ (fun z ↦ S (t, z)) y = -3 * a := fun _ y ↦ by
    have hcd : ContDiffAt ℝ 2 (fun z : Vec3 ↦ ‖z‖ ^ 2) y :=
      (contDiff_id.norm_sq ℝ).contDiffAt
    rw [show (fun z : Vec3 ↦ S (0, z)) = fun z ↦ -(a / 2) * ‖z‖ ^ 2 from rfl,
      laplacian_const_mul_real _ hcd, TauCeti.laplacian_norm_sq, finrank_vec3]
    norm_num; ring
  have hQ : ∀ t y, quantumPotential ℏ M S t y =
      -(ℏ ^ 2 / (2 * M)) * (a ^ 2 * ‖y‖ ^ 2 - 3 * a) := fun t y ↦ by
    rw [quantumPotential_apply, hgradS, hΔS, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hgradI : ∀ t y, ∇ (fun z ↦ I (t, z)) y = 0 := fun _ y ↦ by
    simp [I, gradient]
  have hΔI : ∀ t y, Δ (fun z ↦ I (t, z)) y = 0 := fun _ y ↦ by
    simp [I]
  have hdtS : ∀ t y, deriv (fun s ↦ S (s, y)) t = 0 := fun t y ↦ by
    simp [S]
  have hdtI : ∀ t y, deriv (fun s ↦ I (s, y)) t = -(3 * ℏ ^ 2 * a / (2 * M)) := fun t y ↦ by
    have hfun : (fun s ↦ I (s, y)) = fun s ↦ -(3 * ℏ ^ 2 * a / (2 * M)) * s := rfl
    rw [hfun, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have hcont : IsContinuitySolutionOn Set.univ Set.univ
      (fun z ↦ madelungDensity S z.1 z.2) (fun z ↦ madelungVelocity M I z.1 z.2) := by
    rw [isContinuitySolutionOn_iff]
    intro t _ x _
    refine (madelung_continuity_pointwise_iff M (hS_t t trivial x trivial)
      (hS_x2 t trivial x trivial) (hI_x2 t trivial x trivial)).mpr ?_
    simp [hdtS, hgradI, hΔI]
  have hqhj : IsQuantumHamiltonJacobiOn ℏ M Set.univ Set.univ S I V := by
    rw [isQuantumHamiltonJacobiOn_iff]
    intro t _ x _
    refine ⟨hI_t t trivial x trivial, hI_x2 t trivial x trivial,
      hS_x2 t trivial x trivial, ?_⟩
    rw [hdtI, hgradI, hQ]
    simp only [V, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    ring
  have hsch : IsSchrodingerSolutionOn ℏ M Set.univ Set.univ
      (fun z ↦ madelungWavefunction ℏ S I z.1 z.2) V :=
    (schrodinger_iff_madelung_system hℏ hM hS_t hI_t hS_x2 hI_x2).mpr ⟨hcont, hqhj⟩
  have heul : IsPressureForceEulerSolutionOn Set.univ Set.univ
      (fun z ↦ madelungVelocity M I z.1 z.2)
      (fun z ↦ M⁻¹ • ∇ (quantumPotential ℏ M S z.1) z.2)
      (fun z ↦ -(M⁻¹ • ∇ (fun y ↦ V (z.1, y)) z.2)) :=
    euler_of_quantumHamiltonJacobi hM isOpen_univ isOpen_univ hI_on hS_x hV_diff hqhj
  have hp : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      DifferentiableAt ℝ (fun y ↦ p (t, y)) x ∧
        (madelungDensity S t x)⁻¹ • ∇ (fun y ↦ p (t, y)) x =
          M⁻¹ • ∇ (quantumPotential ℏ M S t) x := by
    intro t _ x _
    have hρ_eq : madelungDensity S t x = Real.exp (-a * ‖x‖ ^ 2) := by
      rw [madelungDensity_apply]; congr 1; simp [S]; ring
    have hg_exp : HasGradientAt (fun y : Vec3 ↦ -a * ‖y‖ ^ 2) ((-2 * a) • x) x := by
      have hfun : (fun y : Vec3 ↦ -a * ‖y‖ ^ 2) = fun y ↦ (-2 * a) / 2 * ‖y‖ ^ 2 + 0 := by
        funext y; ring
      rw [hfun]
      exact TauCeti.hasGradientAt_mul_norm_sq_add (-2 * a) 0 x
    have hp_grad : HasGradientAt (fun y : Vec3 ↦ p (t, y))
        ((-(ℏ ^ 2 * a ^ 2 / M ^ 2) * Real.exp (-a * ‖x‖ ^ 2)) • x) x := by
      have h1 : HasGradientAt (fun y : Vec3 ↦ Real.exp (-a * ‖y‖ ^ 2))
          (Real.exp (-a * ‖x‖ ^ 2) • ((-2 * a) • x)) x :=
        (Real.hasDerivAt_exp (-a * ‖x‖ ^ 2)).comp_hasGradientAt
          (g := fun y : Vec3 ↦ -a * ‖y‖ ^ 2) hg_exp
      rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
      have h2 := h1.const_mul (ℏ ^ 2 * a / (2 * M ^ 2))
      refine h2.congr_fderiv ?_
      ext v
      simp only [smul_apply, toDual_apply_apply, smul_eq_mul, real_inner_smul_left]
      ring
    have hQ_grad : ∇ (quantumPotential ℏ M S t) x = (-(ℏ ^ 2 * a ^ 2 / M)) • x := by
      have hfun : quantumPotential ℏ M S t =
          fun y : Vec3 ↦ (-(ℏ ^ 2 * a ^ 2 / M)) / 2 * ‖y‖ ^ 2 +
            (3 * ℏ ^ 2 * a / (2 * M)) := by
        ext y; rw [hQ]; ring
      rw [hfun, TauCeti.gradient_mul_norm_sq_add]
    refine ⟨hp_grad.differentiableAt, ?_⟩
    rw [hp_grad.gradient, hQ_grad, hρ_eq, smul_smul, smul_smul]
    congr 1
    have hexp_ne : Real.exp (-a * ‖x‖ ^ 2) ≠ 0 := Real.exp_ne_zero _
    field_simp [hM, hexp_ne]
  have heul_fl := eulerFluid_of_quantumHamiltonJacobi_barotropic hM isOpen_univ isOpen_univ
    hI_on hS_x hV_diff hp hqhj
  exact ⟨hsch, hcont, hqhj, heul, heul_fl⟩

/-- Concrete moving plane-wave witness with nonzero constant velocity
$\mathbf{v} = M^{-1} \mathbf{k}$. -/
theorem nonvacuity_plane_wave (ℏ M : ℝ) (hℏ : ℏ ≠ 0) (hM : M ≠ 0) (k : Vec3) :
    let S : ℝ × Vec3 → ℝ := fun _ ↦ 0
    let I : ℝ × Vec3 → ℝ := fun z ↦ ⟪k, z.2⟫_ℝ - (2 * M)⁻¹ * ‖k‖ ^ 2 * z.1
    let V : ℝ × Vec3 → ℝ := fun _ ↦ 0
    (∀ t x, madelungVelocity M I t x = M⁻¹ • k) ∧
    IsSchrodingerSolutionOn ℏ M Set.univ Set.univ
      (fun z ↦ madelungWavefunction ℏ S I z.1 z.2) V ∧
    IsContinuitySolutionOn Set.univ Set.univ
      (fun z ↦ madelungDensity S z.1 z.2)
      (fun z ↦ madelungVelocity M I z.1 z.2) ∧
    IsQuantumHamiltonJacobiOn ℏ M Set.univ Set.univ S I V := by
  intro S I V
  have hgradI : ∀ t x, ∇ (fun y ↦ I (t, y)) x = k := fun t x ↦ by
    have hd : HasGradientAt (fun y : Vec3 ↦ I (t, y)) k x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun y : Vec3 ↦ ⟪k, y⟫_ℝ) (innerSL ℝ k) x :=
        (innerSL ℝ k).hasFDerivAt
      have h2 := h1.sub_const ((2 * M)⁻¹ * ‖k‖ ^ 2 * t)
      convert h2 using 1
      ext v; simp [toDual_apply_apply]
    exact hd.gradient
  have hv : ∀ t x, madelungVelocity M I t x = M⁻¹ • k := fun t x ↦ by
    rw [madelungVelocity_apply, hgradI]
  have hdtI : ∀ t x, deriv (fun s ↦ I (s, x)) t = -(2 * M)⁻¹ * ‖k‖ ^ 2 := fun t x ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ I (s, x)) (-(2 * M)⁻¹ * ‖k‖ ^ 2) t := by
      have h1 := ((hasDerivAt_id t).const_mul ((2 * M)⁻¹ * ‖k‖ ^ 2)).const_sub ⟪k, x⟫_ℝ
      simpa [I] using h1
    exact hd.deriv
  have hI_x2 : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x := fun t _ x _ ↦ by
    dsimp only [I]
    exact (innerSL ℝ k).contDiff.contDiffAt.sub contDiffAt_const
  have hΔI : ∀ t x, Δ (fun y ↦ I (t, y)) x = 0 := fun t x ↦ by
    have hfun : (∇ (fun y ↦ I (t, y))) = fun _ ↦ k := funext (hgradI t)
    rw [← pointwiseDiv_gradient_eq, hfun, TauCeti.PDE.pointwiseDiv_const]
  have hS_t : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      DifferentiableAt ℝ (fun s ↦ S (s, x)) t := fun _ _ _ _ ↦ differentiableAt_const 0
  have hI_t : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      DifferentiableAt ℝ (fun s ↦ I (s, x)) t := fun t _ x _ ↦ by
    dsimp only [I]
    exact (differentiableAt_const _).sub (differentiableAt_id.const_mul _)
  have hS_x2 : ∀ t ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set Vec3),
      ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x := fun _ _ _ _ ↦ contDiffAt_const
  have hcont : IsContinuitySolutionOn Set.univ Set.univ
      (fun z ↦ madelungDensity S z.1 z.2) (fun z ↦ madelungVelocity M I z.1 z.2) := by
    rw [isContinuitySolutionOn_iff]
    intro t _ x _
    refine (madelung_continuity_pointwise_iff M (hS_t t trivial x trivial)
      (hS_x2 t trivial x trivial) (hI_x2 t trivial x trivial)).mpr ?_
    simp [S, hΔI]
  have hqhj : IsQuantumHamiltonJacobiOn ℏ M Set.univ Set.univ S I V := by
    rw [isQuantumHamiltonJacobiOn_iff]
    intro t _ x _
    refine ⟨hI_t t trivial x trivial, hI_x2 t trivial x trivial,
      hS_x2 t trivial x trivial, ?_⟩
    rw [hdtI, hgradI, quantumPotential_apply]
    simp [S, V]
  have hsch := (schrodinger_iff_madelung_system hℏ hM hS_t hI_t hS_x2 hI_x2).mpr ⟨hcont, hqhj⟩
  exact ⟨hv, hsch, hcont, hqhj⟩

/-- Concrete nontrivial quadratic-potential witness for the irrotational force and Poisson
equation on $\mathbb{R}^3$ with constant source $\Lambda_0$. -/
theorem nonvacuity_poisson_quadratic (M Λ₀ : ℝ) (hM : M ≠ 0) :
    let V : Vec3 → ℝ := fun x ↦ (M * Λ₀ / 6) * ‖x‖ ^ 2
    let U : Vec3 → ℝ := fun x ↦ M⁻¹ * V x
    let F : Vec3 → Vec3 := fun x ↦ -(M⁻¹ • ∇ V x)
    (∀ x, U x = (Λ₀ / 6) * ‖x‖ ^ 2) ∧
    (∀ x, F x = -((Λ₀ / 3) • x)) ∧
    (∀ x, vecCurl F x = 0) ∧
    (∀ x, TauCeti.PDE.pointwiseDiv F x = -Λ₀) ∧
    IsPoissonEquationOn Set.univ U (fun _ ↦ Λ₀) := by
  intro V U F
  have hV : ContDiffOn ℝ 2 V Set.univ :=
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).contDiffOn
  obtain ⟨hF_eq, hcurl, hdiv, hpois⟩ := force_curl_zero_and_poisson hM isOpen_univ hV
  have hU_eq : ∀ x, U x = (Λ₀ / 6) * ‖x‖ ^ 2 := fun x ↦ by
    dsimp only [U, V]; field_simp [hM]
  have hgradU : ∀ x, ∇ U x = (Λ₀ / 3) • x := fun x ↦ by
    have hfun : U = fun y : Vec3 ↦ (Λ₀ / 3) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; rw [hU_eq]; ring
    rw [hfun, TauCeti.gradient_mul_norm_sq_add]
  have hΔU : ∀ x, Δ U x = Λ₀ := fun x ↦ by
    have hfun : U = fun y : Vec3 ↦ (Λ₀ / 6) * ‖y‖ ^ 2 := funext hU_eq
    have hcd : ContDiffAt ℝ 2 (fun y : Vec3 ↦ ‖y‖ ^ 2) x :=
      (contDiff_id.norm_sq ℝ).contDiffAt
    rw [hfun, laplacian_const_mul_real _ hcd, TauCeti.laplacian_norm_sq, finrank_vec3]
    norm_num
  rw [isPoissonEquationOn_iff] at hpois ⊢
  refine ⟨hU_eq, fun x ↦ ?_, fun x ↦ hcurl x trivial,
    fun x ↦ ?_, fun x _ ↦ ⟨(hpois x trivial).1, hΔU x⟩⟩
  · have hFx := hF_eq x
    dsimp only [F, U] at hFx ⊢
    rw [hFx, hgradU]
  · have hdivx := hdiv x
    dsimp only [F, U] at hdivx ⊢
    rw [hdivx, hΔU]

end NonVacuity

end Papers.arxiv_2207_14611
