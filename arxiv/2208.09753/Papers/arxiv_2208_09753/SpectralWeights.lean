module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09753.CutoffError

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# Spectral Weights, Integration by Parts, and Quadrature Limit Constants

This module builds the Fourier-side machinery for the asymptotic quadrature error analysis of the
modified trapezoidal rule on `ℝⁿ`:

* Iterated coordinate integration by parts (`fourier_ofReal_eq_ibp`) for `C^N` functions with
  integrable derivatives up to order `N`.
* Temperate growth of `x ↦ s(x) * x^ξ * Ψ(h⁻¹ • x)` and derivative integrability of
  `x ↦ g(x) * s(x) * x^ξ * Ψ(h⁻¹ • x)` for rapidly decaying `C^N` test functions `g`.
* The Fourier modes `I_ξ(h, k)` (`fourierMode`), spectral weights `W_N(ξ, k)` (`spectralWeight`),
  their uniform bound independent of `k`, their `h`-rescaling identity, their `N`-independence
  after dividing by `(2π k_j)^N`, and their conjugate symmetry under `k ↦ -k`.
* The real-valued spectral limit constant `c₂(ξ)` (`quadratureConst2`) and total quadrature
  limit constant `c(ξ) = c₁(ξ) - c₂(ξ)` (`quadratureConst`), independent of `g`, `p`, `N`, and `h`.

## Main declarations

* `fourierMode`: Fourier mode `I_ξ(h, k) = 𝓕 (g · s_ξ · Ψ(·/h)) (k / h)`.
* `spectralWeight`: spectral weight `W_N(ξ, k)` from `N`-fold integration by
  parts.
* `fourier_ofReal_eq_ibp`,
  `HasPolyDecayDeriv.fourierMode_eq_ibp`: integration-by-parts identities.
* `spectralWeight_eq_rescaled`,
  `spectralWeight_div_pow_eq_of_gt`,
  `summable_spectralWeight_div_pow`: rescaling, `N`-independence, and
  summability of spectral weights.
* `quadratureConst2`, `ofReal_quadratureConst2_eq_tsum`,
  `quadratureConst`: real-valued limit constants `c₂(ξ)` and `c(ξ)`.

## Source correspondence

Corresponds to Section 3 (`theorem:Second Main Thm`, `TechnicalLemma`, equations (296)–(309),
(365)–(370)) of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a Class of Weakly
Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`): `fourierMode`, `spectralWeight`,
`HasPolyDecayDeriv.fourierMode_eq_ibp`, `exists_uniform_bound_spectralWeight`,
`spectralWeight_eq_rescaled`, `quadratureConst2`, and `quadratureConst`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Real RealInnerProductSpace

section SpectralWeights

variable {n : ℕ}

/-- Fourier mode `I_ξ(h, k) = 𝓕 (x ↦ g(x) s(x) x^ξ Ψ(x / h)) (h⁻¹ • k)`. -/
def fourierMode (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) (k : Fin n → ℤ) : ℂ :=
  𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
    ((g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x) : ℝ) : ℂ))
    (h⁻¹ • EuclideanSpace.intPoint k)

theorem fourierMode_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) (k : Fin n → ℤ) :
    fourierMode s ξ g h k =
      𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x) : ℝ) : ℂ))
        (h⁻¹ • EuclideanSpace.intPoint k) := by
  rfl

/-- Spectral weight `W_N(ξ, k) = (-i)^N ∫ ∂_j^N(Ψ · s_ξ)(x) e^{-2πi k · x} dx`, where
`j = maxCoord k s.n_pos`. -/
def spectralWeight (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ) (k : Fin n → ℤ) : ℂ :=
  (-Complex.I) ^ N *
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((partialDerivPow (maxCoord k s.n_pos) N
          (fun y ↦ radialCutoff n y * (s y * monomial ξ y)) x : ℝ) : ℂ))
      (EuclideanSpace.intPoint k)

theorem spectralWeight_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ) (k : Fin n → ℤ) :
    spectralWeight s ξ N k =
      (-Complex.I) ^ N *
        𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((partialDerivPow (maxCoord k s.n_pos) N
              (fun y ↦ radialCutoff n y * (s y * monomial ξ y)) x : ℝ) : ℂ))
          (EuclideanSpace.intPoint k) := by
  rfl

/-- Iterated integration by parts along a single coordinate `j : Fin n` for a real-valued `C^N`
function whose derivatives up to order `N` are integrable. -/
theorem fourier_ofReal_eq_ibp {f : EuclideanSpace ℝ (Fin n) → ℝ} (j : Fin n) (N : ℕ)
    (hf_cd : ContDiff ℝ N f)
    (hf_int : ∀ m ≤ N, Integrable (iteratedFDeriv ℝ m f) volume)
    (w : EuclideanSpace ℝ (Fin n)) (hwj : w j ≠ 0) :
    𝓕 (fun x ↦ (f x : ℂ)) w =
      ((-Complex.I / (2 * Real.pi * w j : ℂ)) ^ N) *
        𝓕 (fun x ↦ (partialDerivPow j N f x : ℂ)) w := by
  have hstep : ∀ m < N,
      𝓕 (fun x ↦ (partialDerivPow j (m + 1) f x : ℂ)) w =
        (2 * Real.pi * Complex.I * (w j : ℂ)) * 𝓕 (fun x ↦ (partialDerivPow j m f x : ℂ)) w := by
    intro m hm
    let fm : EuclideanSpace ℝ (Fin n) → ℝ := partialDerivPow j m f
    have hfm_cd : ContDiff ℝ 1 fm :=
      contDiff_partialDerivPow hf_cd j m (by
        have : 1 + m ≤ N := by omega
        exact_mod_cast this)
    have hfm_int : Integrable (fun x ↦ (fm x : ℂ)) volume := by
      have hmle : m ≤ N := le_of_lt hm
      refine (hf_int m hmle).norm.mono'
        (Complex.continuous_ofReal.comp hfm_cd.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_partialDerivPow_le_norm_iteratedFDeriv
        (hf_cd.of_le (by exact_mod_cast hmle)) j x
    have hfm_diff : Differentiable ℝ (fun x ↦ (fm x : ℂ)) :=
      Complex.ofRealCLM.differentiable.comp (hfm_cd.differentiable one_ne_zero)
    have hfm_fderiv_int : Integrable (fderiv ℝ (fun x ↦ (fm x : ℂ))) volume := by
      have hfd_eq : fderiv ℝ (fun x ↦ (fm x : ℂ)) =
          fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ fm x) := by
        funext x
        exact (Complex.ofRealCLM.hasFDerivAt.comp x
          (hfm_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hfd_eq]
      have hm1 : m + 1 ≤ N := hm
      have hcdm1 : ContDiff ℝ (m + 1) f := hf_cd.of_le (by exact_mod_cast hm1)
      have hdom : Integrable (fun x ↦ (n : ℝ) * ‖iteratedFDeriv ℝ (m + 1) f x‖) volume :=
        (hf_int (m + 1) hm1).norm.const_mul (n : ℝ)
      have hmeas : AEStronglyMeasurable
          (fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ fm x)) volume := by
        have hcont : Continuous (fun x ↦ fderiv ℝ fm x) := hfm_cd.continuous_fderiv one_ne_zero
        exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) ℝ ℂ
          Complex.ofRealCLM).continuous.comp hcont).aestronglyMeasurable
      refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
      have hcomp_le : ‖Complex.ofRealCLM.comp (fderiv ℝ fm x)‖ ≤ ‖fderiv ℝ fm x‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hnorm1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
        exact mul_le_of_le_one_left (norm_nonneg _) hnorm1
      refine hcomp_le.trans ?_
      have hfd_le : ‖fderiv ℝ fm x‖ ≤ ∑ l : Fin n, ‖fderiv ℝ fm x (EuclideanSpace.single l 1)‖ := by
        have h1 : ‖iteratedFDeriv ℝ 1 fm x‖ ≤
            ∑ r : Fin 1 → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) fm x‖ :=
          TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hfm_cd x
        rw [norm_iteratedFDeriv_one] at h1
        refine h1.trans (le_of_eq ?_)
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun r ↦ ?_
        simp [TauCeti.coordinateDeriv_cons]
      refine hfd_le.trans ?_
      have hterm : ∀ l : Fin n,
          ‖fderiv ℝ fm x (EuclideanSpace.single l 1)‖ ≤
            ‖iteratedFDeriv ℝ (m + 1) f x‖ := fun l ↦ by
        have heq : fderiv ℝ fm x (EuclideanSpace.single l 1) =
            TauCeti.coordinateDeriv (l :: List.replicate m j) f x := by
          rw [TauCeti.coordinateDeriv_cons, ← partialDerivPow_def]
        rw [heq]
        have h1 :=
          TauCeti.norm_coordinateDeriv_le (l :: List.replicate m j) (by simpa using hcdm1) x
        have hlen : (l :: List.replicate m j).length = m + 1 := by simp
        rwa [hlen] at h1
      calc ∑ l : Fin n, ‖fderiv ℝ fm x (EuclideanSpace.single l 1)‖
          ≤ ∑ _l : Fin n, ‖iteratedFDeriv ℝ (m + 1) f x‖ := Finset.sum_le_sum fun l _ ↦ hterm l
        _ = (n : ℝ) * ‖iteratedFDeriv ℝ (m + 1) f x‖ := by simp
    have hibp := TauCeti.fourier_fderiv_apply hfm_int hfm_diff hfm_fderiv_int
      (EuclideanSpace.single j 1) w
    have hinner : ⟪w, EuclideanSpace.single j (1 : ℝ)⟫ = w j := by
      simp [EuclideanSpace.inner_single_right]
    have hderiv_eq : (fun x ↦ fderiv ℝ (fun y ↦ (fm y : ℂ)) x (EuclideanSpace.single j 1)) =
        fun x ↦ (partialDerivPow j (m + 1) f x : ℂ) := by
      funext x
      have hfd : fderiv ℝ (fun y ↦ (fm y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ fm x) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x
          (hfm_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, partialDerivPow_succ]
      rfl
    rw [hderiv_eq, hinner, smul_eq_mul] at hibp
    exact hibp
  have hne : (2 * Real.pi * (w j : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.2 hwj)
  have hfac : (-Complex.I / (2 * Real.pi * (w j : ℂ))) * (2 * Real.pi * Complex.I * (w j : ℂ)) =
      1 := by
    calc (-Complex.I / (2 * Real.pi * (w j : ℂ))) * (2 * Real.pi * Complex.I * (w j : ℂ))
        = (-(Complex.I * Complex.I)) *
            ((2 * Real.pi * (w j : ℂ)) / (2 * Real.pi * (w j : ℂ))) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg, div_self hne, one_mul]
  have hind : ∀ k ≤ N,
      𝓕 (fun x ↦ (f x : ℂ)) w =
        ((-Complex.I / (2 * Real.pi * w j : ℂ)) ^ k) *
          𝓕 (fun x ↦ (partialDerivPow j k f x : ℂ)) w := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [partialDerivPow_zero]
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), hstep k hk]
      calc (-Complex.I / (2 * Real.pi * (w j : ℂ))) ^ k *
            𝓕 (fun x ↦ (partialDerivPow j k f x : ℂ)) w
          = (-Complex.I / (2 * Real.pi * (w j : ℂ))) ^ k *
              ((-Complex.I / (2 * Real.pi * (w j : ℂ))) *
                (2 * Real.pi * Complex.I * (w j : ℂ))) *
              𝓕 (fun x ↦ (partialDerivPow j k f x : ℂ)) w := by
            rw [hfac, mul_one]
        _ = (-Complex.I / (2 * Real.pi * (w j : ℂ))) ^ (k + 1) *
              ((2 * Real.pi * Complex.I * (w j : ℂ)) *
                𝓕 (fun x ↦ (partialDerivPow j k f x : ℂ)) w) := by
            rw [pow_succ]
            ring
  exact hind N le_rfl

/-- Helper: scaling norm of `compContinuousLinearMap` by a scalar dilation `c > 0`. -/
private lemma norm_compContinuousLinearMap_smul {r : ℕ} {c : ℝ} (hc : 0 < c)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ‖M.compContinuousLinearMap (fun _ ↦
        ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') :
          EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))‖ = c ^ r * ‖M‖ := by
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have heq : M.compContinuousLinearMap
      (fun _ ↦ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) = (c ^ r) • M := by
    ext v
    have hv : (fun i : Fin r ↦
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (v i)) =
        fun i : Fin r ↦ c • v i := by
      funext i; rfl
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hv, M.map_smul_univ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [heq, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le r)]

/-- Homogeneity of `iteratedFDeriv ℝ r s` on `ℝⁿ \ {0}`:
`‖D^r s(x)‖ = ‖x‖ ^ (δ - n - r) * ‖D^r s(x / ‖x‖)‖`. -/
private lemma norm_iteratedFDeriv_kernel_hom (s : WeaklySingularKernel n) (r : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖ =
      ‖x‖ ^ (s.δ - n - r) *
        ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) (‖x‖⁻¹ • x)‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set w : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero hnx.ne') hx
  have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
  have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ s (‖x‖ • y)) =ᶠ[𝓝 w]
      fun y ↦ (‖x‖ ^ (s.δ - n)) • s y := by
    filter_upwards [hopen.mem_nhds (Set.mem_compl_singleton_iff.2 hw)] with y hy
    exact s.dilation (Set.mem_compl_singleton_iff.1 hy) hnx
  have h1 : iteratedFDeriv ℝ r (fun y ↦ s (‖x‖ • y)) w =
      iteratedFDeriv ℝ r (fun y ↦ (‖x‖ ^ (s.δ - n)) • s y) w :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖x‖ hnx.ne')
  have hA_eq : (s : EuclideanSpace ℝ (Fin n) → ℝ) ∘ A = fun y ↦ s (‖x‖ • y) := by
    funext y; rfl
  have hAw : A w = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hL : iteratedFDeriv ℝ r (fun y ↦ s (‖x‖ • y)) w =
      (iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x).compContinuousLinearMap
        fun _ ↦ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    have hcomp := A.iteratedFDerivWithin_comp_right (s : EuclideanSpace ℝ (Fin n) → ℝ)
      hopen.uniqueDiffOn (by rw [hAw]; exact Set.mem_compl_singleton_iff.2 hx) r
    have hpre : A ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) = {0}ᶜ := by
      ext y; simp [A, hnx.ne']
    rw [hpre, hA_eq, hAw, iteratedFDerivWithin_of_isOpen r hopen (Set.mem_compl_singleton_iff.2 hw),
      iteratedFDerivWithin_of_isOpen r hopen (Set.mem_compl_singleton_iff.2 hx)] at hcomp
    exact hcomp
  have h2 : iteratedFDeriv ℝ r (fun y ↦ (‖x‖ ^ (s.δ - n)) • s y) w =
      (‖x‖ ^ (s.δ - n)) • iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) w := by
    have hsmul_clm : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (‖x‖ ^ (s.δ - n))) ∘
        (s : EuclideanSpace ℝ (Fin n) → ℝ) = fun y ↦ (‖x‖ ^ (s.δ - n)) • s y := by
      funext y; simp [mul_comm]
    rw [← hsmul_clm, ContinuousLinearMap.iteratedFDeriv_comp_left _
      (s.contDiffOn_compl_zero.contDiffAt (hopen.mem_nhds (Set.mem_compl_singleton_iff.2 hw)))
      (by simp : (r : WithTop ℕ∞) ≤ ∞)]
    ext v
    simp [mul_comm]
  have hnormL := norm_compContinuousLinearMap_smul hnx
    (iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x)
  have hnorm_eq : ‖x‖ ^ r * ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖ =
      ‖x‖ ^ (s.δ - n) * ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) w‖ := by
    rw [← hnormL, ← hL, h1, h2, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _)]
  have hpow_ne : ‖x‖ ^ r ≠ 0 := pow_ne_zero r hnx.ne'
  have hexp : ‖x‖ ^ (s.δ - n) / ‖x‖ ^ r = ‖x‖ ^ (s.δ - n - r) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast ‖x‖ r, ← Real.rpow_neg hnx.le, ← Real.rpow_add hnx]
    rfl
  calc ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖
      = (‖x‖ ^ r * ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖) / ‖x‖ ^ r := by
        field_simp [hpow_ne]
    _ = (‖x‖ ^ (s.δ - n) * ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) w‖) /
          ‖x‖ ^ r := by rw [hnorm_eq]
    _ = (‖x‖ ^ (s.δ - n) / ‖x‖ ^ r) *
          ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) w‖ := by ring
    _ = ‖x‖ ^ (s.δ - n - r) *
          ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) w‖ := by rw [hexp]

/-- Global radial bound `‖D^r s(x)‖ ≤ Cs * ‖x‖ ^ (δ - n - r)` on `ℝⁿ \ {0}`. -/
private lemma exists_bound_norm_iteratedFDeriv_kernel (s : WeaklySingularKernel n) (r : ℕ) :
    ∃ Cs > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Cs * ‖x‖ ^ (s.δ - n - r) := by
  have hK : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ({0}ᶜ) := fun w hw ↦ by
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    exact Set.mem_compl_singleton_iff.2 (norm_pos_iff.1 (by linarith))
  have hcd_r : ContDiffOn ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) {0}ᶜ :=
    s.contDiffOn_compl_zero.of_le (by simp)
  have hcont_within : ContinuousOn
      (fun w ↦ ‖iteratedFDerivWithin ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) {0}ᶜ w‖)
      (Metric.sphere 0 1) :=
    ((hcd_r.continuousOn_iteratedFDerivWithin le_rfl hopen.uniqueDiffOn).mono hsub).norm
  have hcont : ContinuousOn
      (fun w ↦ ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) w‖) (Metric.sphere 0 1) :=
    hcont_within.congr fun w hw ↦ by
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen r hopen (hsub hw)]
  obtain ⟨Ms, hMs⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max Ms 0 + 1, by positivity, fun x hx ↦ ?_⟩
  rw [norm_iteratedFDeriv_kernel_hom s r hx, mul_comm]
  have hw : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.2 hx), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have h1 : ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) (‖x‖⁻¹ • x)‖ ≤ max Ms 0 + 1 := by
    have := hMs _ hw
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    linarith [le_max_left Ms 0]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg x) _)

/-- Every monomial `x ↦ x^ξ` has temperate growth on `ℝⁿ`. -/
private lemma hasTemperateGrowth_monomial (ξ : Fin n → ℕ) :
    Function.HasTemperateGrowth (monomial ξ) := by
  have hmon_eq : monomial ξ = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, x i ^ ξ i :=
    funext fun x ↦ monomial_def ξ x
  rw [hmon_eq]
  have hprod : ∀ S : Finset (Fin n),
      Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ S, x i ^ ξ i) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [Function.HasTemperateGrowth.const]
    | insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hproj : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) :=
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasTemperateGrowth
      have hpow : ∀ k : ℕ, Function.HasTemperateGrowth
          (fun x : EuclideanSpace ℝ (Fin n) ↦ x a ^ k) := by
        intro k
        induction k with
        | zero => simp [Function.HasTemperateGrowth.const]
        | succ k ihk =>
          simp_rw [pow_succ]
          exact ihk.mul hproj
      exact (hpow (ξ a)).mul ih
  exact hprod Finset.univ

/-- `x ↦ s(x) * x^ξ * Ψ(h⁻¹ • x)` has temperate growth on `ℝⁿ` for `h > 0`. -/
theorem hasTemperateGrowth_kernel_monomial_cutoff (s : WeaklySingularKernel n)
    (ξ : Fin n → ℕ) {h : ℝ} (hh : 0 < h) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin n) ↦ s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ s x * radialCutoff n (h⁻¹ • x)
  have hu_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < h / 2
    · have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have hyn : ‖h⁻¹ • y‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
          have h1 : h⁻¹ * ‖y‖ < h⁻¹ * (h / 2) := mul_lt_mul_of_pos_left hy (inv_pos.2 hh)
          have hcancel : h⁻¹ * (h / 2) = 1 / 2 := by field_simp [hh.ne']
          exact le_of_lt (hcancel ▸ h1)
        simp [u, radialCutoff_eq_zero_of_norm_le hyn]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        simp only [norm_zero, not_lt] at hx
        exact not_le.2 (half_pos hh) hx
      have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
      have hs_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) (s : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        s.contDiffOn_compl_zero.contDiffAt (hopen.mem_nhds (Set.mem_compl_singleton_iff.2 hx0))
      have hc_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y ↦ radialCutoff n (h⁻¹ • y)) x :=
        ((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).contDiffAt
      exact hs_at.mul hc_at
  have hs_bd : ∀ r : ℕ, ∃ Cs > 0, ∀ x : EuclideanSpace ℝ (Fin n), h / 2 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ r (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Cs := by
    intro r
    obtain ⟨C0, hC0, hbd⟩ := exists_bound_norm_iteratedFDeriv_kernel s r
    refine ⟨C0 * (h / 2) ^ (s.δ - n - r), by positivity, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hx)
    have h2 : ‖x‖ ^ (s.δ - n - r) ≤ (h / 2) ^ (s.δ - n - r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hx
        (by linarith [s.hδ_lt, Nat.cast_nonneg (α := ℝ) r])
    exact (hbd x hx0).trans (mul_le_mul_of_nonneg_left h2 hC0.le)
  have hΨ_bd : ∀ r : ℕ, ∃ CΨ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ r (fun y ↦ radialCutoff n (h⁻¹ • y)) x‖ ≤ CΨ := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hmem := radialCutoff_mem_Icc (h⁻¹ • x)
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hmem.1]
      exact hmem.2
    · have hcomp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦
          radialCutoff n (h⁻¹ • y)) :=
        (contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)
      have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h) :=
        isCompact_closedBall 0 h
      obtain ⟨MΨ, hMΨ⟩ := hK.exists_bound_of_continuousOn
        (hcomp.continuous_iteratedFDeriv (by simp)).norm.continuousOn
      refine ⟨max MΨ 0 + 1, by positivity, fun x ↦ ?_⟩
      by_cases hxh : ‖x‖ ≤ h
      · have h1 := hMΨ x (by simpa [Metric.mem_closedBall, dist_zero_right] using hxh)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        linarith [le_max_left MΨ 0]
      · have hgt : h < ‖x‖ := not_le.1 hxh
        have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ radialCutoff n (h⁻¹ • y)) =ᶠ[𝓝 x]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
          have hy1 : 1 ≤ ‖h⁻¹ • y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
            have : h⁻¹ * h ≤ h⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.2 hh.le)
            rwa [inv_mul_cancel₀ hh.ne'] at this
          exact radialCutoff_eq_one_of_one_le_norm hy1
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds, iteratedFDeriv_const_of_ne hr,
          Pi.zero_apply, norm_zero]
        positivity
  have hu_temp : Function.HasTemperateGrowth u := by
    refine ⟨hu_smooth, fun r ↦ ?_⟩
    choose Cs hCs_pos hCs using hs_bd
    choose CΨ hCΨ_pos hCΨ using hΨ_bd
    refine ⟨0, ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Cs l * CΨ (r - l), fun x ↦ ?_⟩
    simp only [pow_zero, mul_one]
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * Cs l * CΨ (r - l) :=
      Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs_pos l).le) (hCΨ_pos (r - l)).le
    by_cases hx : ‖x‖ < h / 2
    · have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have hyn : ‖h⁻¹ • y‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
          have h1 : h⁻¹ * ‖y‖ < h⁻¹ * (h / 2) := mul_lt_mul_of_pos_left hy (inv_pos.2 hh)
          have hcancel : h⁻¹ * (h / 2) = 1 / 2 := by field_simp [hh.ne']
          exact le_of_lt (hcancel ▸ h1)
        simp [u, radialCutoff_eq_zero_of_norm_le hyn]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds]
      rcases eq_or_ne r 0 with rfl | hr0
      · simpa [norm_iteratedFDeriv_zero] using hsum_nn
      · simpa [iteratedFDeriv_const_of_ne hr0] using hsum_nn
    · have hxge : h / 2 ≤ ‖x‖ := not_lt.1 hx
      have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hxge)
      have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
      have hΨ_cd : ContDiffOn ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦
          radialCutoff n (h⁻¹ • y)) {0}ᶜ :=
        (((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).of_le (by simp)).contDiffOn
      have hle := norm_iteratedFDerivWithin_mul_le (s.contDiffOn_compl_zero.of_le (by simp))
        hΨ_cd hopen.uniqueDiffOn (Set.mem_compl_singleton_iff.2 hx0) le_rfl
      rw [iteratedFDerivWithin_of_isOpen r hopen (Set.mem_compl_singleton_iff.2 hx0)] at hle
      refine hle.trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [iteratedFDerivWithin_of_isOpen l hopen (Set.mem_compl_singleton_iff.2 hx0),
        iteratedFDerivWithin_of_isOpen (r - l) hopen (Set.mem_compl_singleton_iff.2 hx0)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCs l x hxge) (Nat.cast_nonneg _))
        (hCΨ (r - l) x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCs_pos l).le)
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) =
      fun x ↦ u x * monomial ξ x := by
    funext x; simp only [u]; ring
  rw [heq]
  exact hu_temp.mul (hasTemperateGrowth_monomial ξ)

/-- Smoothness and integrability of derivatives up to order `N` for
`x ↦ g(x) * s(x) * x^ξ * Ψ(h⁻¹ • x)`. -/
theorem HasPolyDecayDeriv.contDiff_and_integrable_cutoff_prod {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ N (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) ∧
    ∀ m ≤ N, Integrable (iteratedFDeriv ℝ m
      (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x))) volume := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ s x * monomial ξ x * radialCutoff n (h⁻¹ • x)
  have hψ_temp : Function.HasTemperateGrowth ψ :=
    hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
  have hf_eq : (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) =
      fun x ↦ g x * ψ x := by
    funext x; simp only [ψ]; ring
  have hf_cd : ContDiff ℝ N (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) := by
    rw [hf_eq]
    exact hg.contDiff.mul (hψ_temp.1.of_le (by simp))
  refine ⟨hf_cd, fun m hm ↦ ?_⟩
  have hterm_int : ∀ l ∈ Finset.range (m + 1),
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (m - l) ψ x‖) volume := by
    intro l hl
    have hlN : l ≤ N := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans hm
    obtain ⟨K, Cψ, hCψ⟩ := hψ_temp.2 (m - l)
    have hCψ0 : 0 ≤ Cψ := by
      have h0 := hCψ 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at h0
      exact (norm_nonneg _).trans h0
    obtain ⟨Bg, _, hBg⟩ := hg.decay (K + n + 1) l hlN
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((m.choose l : ℝ) * Bg * Cψ) * (1 + ‖x‖) ^ (-((n : ℝ) + 1))) volume := by
      have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n : ℝ) + 1 := by
        rw [finrank_euclideanSpace_fin]; linarith
      exact (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (μ := volume) hdim).const_mul _
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (m - l) ψ x‖) volume :=
      ((continuous_const.mul
        (hg.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hlN)).norm).mul
        (hψ_temp.1.continuous_iteratedFDeriv (by simp)).norm).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hpos1 : 0 < 1 + ‖x‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow_split : (1 + ‖x‖) ^ (K + n + 1) = (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (n + 1) := by
      rw [← pow_add, add_assoc]
    have hgx : ‖iteratedFDeriv ℝ l g x‖ * (1 + ‖x‖) ^ K ≤ Bg * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
      rw [Real.rpow_neg hpos1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos1 _)]
      have hr : (1 + ‖x‖) ^ ((n : ℝ) + 1) = (1 + ‖x‖) ^ (n + 1) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [hr]
      calc ‖iteratedFDeriv ℝ l g x‖ * (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (n + 1)
          = (1 + ‖x‖) ^ (K + n + 1) * ‖iteratedFDeriv ℝ l g x‖ := by rw [hpow_split]; ring
        _ ≤ Bg := hBg x
    calc (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (m - l) ψ x‖
        ≤ (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * (Cψ * (1 + ‖x‖) ^ K) := by
          have h1 := hCψ x
          gcongr
      _ = (m.choose l : ℝ) * Cψ * (‖iteratedFDeriv ℝ l g x‖ * (1 + ‖x‖) ^ K) := by ring
      _ ≤ (m.choose l : ℝ) * Cψ * (Bg * (1 + ‖x‖) ^ (-((n : ℝ) + 1))) := by gcongr
      _ = (m.choose l : ℝ) * Bg * Cψ * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by ring
  have hsum_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (m - l) ψ x‖) volume := by
    have hfold : ∀ S : Finset ℕ, (∀ l ∈ S, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (m - l) ψ x‖) volume) →
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ l ∈ S, (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (m - l) ψ x‖)
          volume := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hS
        simp_rw [Finset.sum_insert ha]
        exact (hS a (Finset.mem_insert_self a S)).add
          (ih fun l hl ↦ hS l (Finset.mem_insert_of_mem hl))
    exact hfold _ hterm_int
  refine hsum_int.mono'
    (hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [hf_eq]
  exact norm_iteratedFDeriv_mul_le (hg.contDiff.of_le (by exact_mod_cast hm))
    (hψ_temp.1.of_le (by simp)) x le_rfl

/-- Integration-by-parts formula for the Fourier mode `I_ξ(h, k)`:
for `k ≠ 0` and `j = maxCoord k s.n_pos`,
`I_ξ(h, k) = (-i h / (2π k_j))^N * 𝓕 (∂_j^N (g · s_ξ · Ψ(h⁻¹ • ·))) (h⁻¹ • k)`. -/
theorem HasPolyDecayDeriv.fourierMode_eq_ibp {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    {h : ℝ} (hh : 0 < h) {k : Fin n → ℤ} (hk : k ≠ 0) :
    fourierMode s ξ g h k =
      ((-Complex.I * (h : ℂ) / (2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ)) ^ N) *
        𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((partialDerivPow (maxCoord k s.n_pos) N
              (fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) x : ℝ) : ℂ))
          (h⁻¹ • EuclideanSpace.intPoint k) := by
  obtain ⟨hf_cd, hf_int⟩ := hg.contDiff_and_integrable_cutoff_prod s ξ hh
  have hwj : (h⁻¹ • EuclideanSpace.intPoint k) (maxCoord k s.n_pos) ≠ 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.intPoint_apply]
    exact mul_ne_zero (inv_ne_zero hh.ne') (Int.cast_ne_zero.2 (maxCoord_apply_ne_zero hk s.n_pos))
  rw [fourierMode_def, fourier_ofReal_eq_ibp (maxCoord k s.n_pos) N hf_cd hf_int _ hwj]
  congr 2
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.intPoint_apply, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have hkC : ((k (maxCoord k s.n_pos) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Int.cast_ne_zero.2 (maxCoord_apply_ne_zero hk s.n_pos))
  field_simp [hhC, hkC, Complex.ofReal_ne_zero.2 Real.pi_ne_zero]

private lemma contDiff_radialCutoff_mul_kernel_monomial (s : WeaklySingularKernel n)
    (ξ : Fin n → ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ radialCutoff n y * (s y * monomial ξ y)) := by
  have ht := hasTemperateGrowth_kernel_monomial_cutoff s ξ one_pos
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ radialCutoff n y * (s y * monomial ξ y)) =
      fun x ↦ s x * monomial ξ x * radialCutoff n ((1 : ℝ)⁻¹ • x) := by
    funext x; simp [mul_comm, mul_left_comm]
  rw [heq]
  exact ht.1

/-- Smoothness and integrability of `∂_j^N (Ψ · s_ξ)` when `N > s.δ + |ξ|₁`. -/
theorem integrable_partialDerivPow_cutoff_kernel_monomial (s : WeaklySingularKernel n)
    (ξ : Fin n → ℕ) (j : Fin n) {N : ℕ} (hN : s.δ + (∑ i : Fin n, ξ i : ℕ) < N) :
    Integrable (partialDerivPow j N (fun y ↦ radialCutoff n y * (s y * monomial ξ y))) volume := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialCutoff n y * (s y * monomial ξ y)
  have hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u :=
    contDiff_radialCutoff_mul_kernel_monomial s ξ
  have hcont : Continuous (partialDerivPow j N u) :=
    (contDiff_partialDerivPow (m := (0 : ℕ)) hu_cd j N (by simp)).continuous
  have hball : IntegrableOn (partialDerivPow j N u) (Metric.closedBall 0 2) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)
  obtain ⟨A, _, hA⟩ := exists_bound_partialDerivPow_kernel_mul_monomial s ξ N j
  have hext : IntegrableOn (partialDerivPow j N u)
      {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} volume := by
    have hdom := (integrableOn_exterior_norm_rpow s.n_pos zero_lt_one
      (α := -((n : ℝ) - s.δ + N - (∑ i : Fin n, ξ i : ℕ))) (by linarith)).const_mul A
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with
      x hx
    have hx1 : (1 : ℝ) < ‖x‖ := hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx1)
    have hev : u =ᶠ[𝓝 x] fun y ↦ s y * monomial ξ y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx1] with y hy
      simp [u, radialCutoff_eq_one_of_one_le_norm hy.le]
    rw [partialDerivPow_congr_of_eventuallyEq hev j N, Real.norm_eq_abs]
    refine (hA x hx0).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg x)]
  have hunion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 ∪
      {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} = Set.univ := by
    ext x
    simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    by_cases h : ‖x‖ ≤ 2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← hunion]
  exact hball.union hext

/-- Uniform bound on `‖spectralWeight s ξ N k‖` independent of `k`. -/
theorem exists_uniform_bound_spectralWeight (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ) :
    ∃ M > 0, ∀ k : Fin n → ℤ, ‖spectralWeight s ξ N k‖ ≤ M := by
  let I : Fin n → ℝ := fun j ↦
    ∫ x, ‖partialDerivPow j N (fun y ↦ radialCutoff n y * (s y * monomial ξ y)) x‖
  set M : ℝ := (∑ j : Fin n, I j) + 1
  have hI0 : ∀ j : Fin n, 0 ≤ I j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨M, by
    have : 0 ≤ ∑ j : Fin n, I j := Finset.sum_nonneg fun j _ ↦ hI0 j
    linarith, fun k ↦ ?_⟩
  rw [spectralWeight_def, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hcongr :
      (∫ x, ‖((partialDerivPow (maxCoord k s.n_pos) N
          (fun y ↦ radialCutoff n y * (s y * monomial ξ y)) x : ℝ) : ℂ)‖) =
        I (maxCoord k s.n_pos) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [Complex.norm_real]
  rw [hcongr]
  have hle : I (maxCoord k s.n_pos) ≤ ∑ j : Fin n, I j :=
    Finset.single_le_sum (fun j _ ↦ hI0 j) (Finset.mem_univ _)
  linarith

/-- Rescaling identity for `W_N(ξ, k)`:
`W_N(ξ, k) = (-i)^N * h^(N - s.δ - |ξ|₁) * 𝓕 (∂_j^N (Ψ(h⁻¹ • ·) * s_ξ)) (h⁻¹ • k)`. -/
theorem spectralWeight_eq_rescaled (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ)
    (k : Fin n → ℤ) {h : ℝ} (hh : 0 < h) :
    spectralWeight s ξ N k =
      (-Complex.I) ^ N * ((h ^ ((N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) *
        𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((partialDerivPow (maxCoord k s.n_pos) N
              (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
          (h⁻¹ • EuclideanSpace.intPoint k) := by
  set j := maxCoord k s.n_pos
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialCutoff n y * (s y * monomial ξ y)
  have hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u :=
    contDiff_radialCutoff_mul_kernel_monomial s ξ
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ((partialDerivPow j N u y : ℝ) : ℂ)
  have hcov := TauCeti.fourier_comp_smul f h⁻¹ (h⁻¹ • EuclideanSpace.intPoint k)
  rw [finrank_euclideanSpace_fin, inv_inv, smul_smul, mul_inv_cancel₀ hh.ne', one_smul,
    inv_pow, abs_inv, abs_of_pos (pow_pos hh n), inv_inv] at hcov
  have hF_u : 𝓕 f (EuclideanSpace.intPoint k) =
      ((h ^ (-(n : ℝ)) : ℝ) : ℂ) * 𝓕 (fun x ↦ f (h⁻¹ • x)) (h⁻¹ • EuclideanSpace.intPoint k) := by
    rw [Complex.real_smul] at hcov
    have hne : ((h ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero n hh.ne')
    have hpow : ((h ^ (-(n : ℝ)) : ℝ) : ℂ) = (((h ^ n : ℝ) : ℂ))⁻¹ := by
      rw [Real.rpow_neg hh.le, Real.rpow_natCast, Complex.ofReal_inv]
    rw [hpow, hcov, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hderiv_rel : ∀ x : EuclideanSpace ℝ (Fin n),
      partialDerivPow j N u (h⁻¹ • x) =
        h ^ ((N : ℝ) + n - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
          partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x := by
    intro x
    have hcomp := partialDerivPow_comp_smul (f := u) h⁻¹ j N (hu_cd.of_le (by simp)) x
    have hu_scale : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (h⁻¹ • y)) =
        fun y ↦ h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
          (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) := by
      funext y
      by_cases hy0 : y = 0
      · subst hy0; simp [u]
      · simp only [u, s.dilation hy0 (inv_pos.2 hh), monomial_smul, inv_pow]
        have h1 : (h⁻¹) ^ (s.δ - n) * (h ^ (∑ i : Fin n, ξ i))⁻¹ =
            h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) := by
          rw [Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_natCast h (∑ i : Fin n, ξ i),
            ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
          congr 1
          ring
        calc radialCutoff n (h⁻¹ • y) *
              ((h⁻¹) ^ (s.δ - n) * s y * ((h ^ (∑ i : Fin n, ξ i))⁻¹ * monomial ξ y))
            = ((h⁻¹) ^ (s.δ - n) * (h ^ (∑ i : Fin n, ξ i))⁻¹) *
                (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) := by ring
          _ = h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
                (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) := by rw [h1]
    have hderiv_const :
        partialDerivPow j N (fun y ↦ h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
            (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))) x =
          h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
            partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x := by
      have hcd_v : ContDiff ℝ N (fun y : EuclideanSpace ℝ (Fin n) ↦
          radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) := by
        have ht := hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
        have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
              radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) =
            fun y ↦ s y * monomial ξ y * radialCutoff n (h⁻¹ • y) := by
          funext y; ring
        rw [heq]
        exact ht.1.of_le (by simp)
      rw [partialDerivPow_mul isOpen_univ j N contDiff_const.contDiffOn hcd_v.contDiffOn
        (Set.mem_univ x)]
      rw [Finset.sum_eq_single N]
      · simp
      · intro l hl hlN
        have hpos : 1 ≤ N - l := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          omega
        rw [partialDerivPow_eq_zero_of_eventuallyEq_const Filter.EventuallyEq.rfl j hpos]
        ring
      · intro hNmem
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self N)) hNmem
    rw [hu_scale, hderiv_const] at hcomp
    have hmul : partialDerivPow j N u (h⁻¹ • x) =
        h ^ N * (h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
          partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x) := by
      calc partialDerivPow j N u (h⁻¹ • x)
          = h ^ N * ((h⁻¹) ^ N * partialDerivPow j N u (h⁻¹ • x)) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul]
        _ = h ^ N * (h ^ ((n : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) *
              partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x) := by
            rw [← hcomp]
    rw [hmul, ← mul_assoc, ← Real.rpow_natCast h N, ← Real.rpow_add hh]
    congr 2
    ring
  rw [spectralWeight_def]
  change (-Complex.I) ^ N * 𝓕 f (EuclideanSpace.intPoint k) = _
  rw [hF_u]
  have hfun : (fun x ↦ f (h⁻¹ • x)) = fun x ↦
      ((h ^ ((N : ℝ) + n - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) •
        ((partialDerivPow j N
          (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ) := by
    funext x
    simp only [f, hderiv_rel x, Complex.ofReal_mul, smul_eq_mul]
  have hfourier_smul :
      𝓕 (fun x ↦ ((h ^ ((N : ℝ) + n - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) •
        ((partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) :
          ℂ)) (h⁻¹ • EuclideanSpace.intPoint k) =
      ((h ^ ((N : ℝ) + n - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) *
        𝓕 (fun x ↦ ((partialDerivPow j N
          (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
          (h⁻¹ • EuclideanSpace.intPoint k) := by
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [hfun, hfourier_smul, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hh]
  congr 2
  have hexp : -(n : ℝ) + ((N : ℝ) + n - s.δ - (∑ i : Fin n, ξ i : ℕ)) =
      (N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ) := by ring
  rw [hexp]

/-- Canonical integration-by-parts order `N₀(s, ξ) = ⌊max (1 + s.δ + |ξ|₁) n⌋₊ + 1` used to define
`quadratureConst2 s ξ` independently of `N`, `p`, and `g`. -/
def canonicalIBPOrder (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) : ℕ :=
  Nat.floor (max (1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ)) + 1

theorem canonicalIBPOrder_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    canonicalIBPOrder s ξ = Nat.floor (max (1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ)) + 1 := by
  rfl

theorem lt_canonicalIBPOrder (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    max (1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < (canonicalIBPOrder s ξ : ℝ) := by
  rw [canonicalIBPOrder_def]
  push_cast
  exact Nat.lt_floor_add_one _

/-- Homogeneous radial bound on `‖D^r (monomial ξ)(x)‖` for `1 ≤ ‖x‖`. -/
private lemma exists_bound_norm_iteratedFDeriv_monomial (ξ : Fin n → ℕ) (r : ℕ) :
    ∃ Cm > 0, ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ r (monomial ξ) x‖ ≤ Cm * ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) - (r : ℝ)) := by
  have hK : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  obtain ⟨Mm, hMm⟩ := hK.exists_bound_of_continuousOn
    (((contDiff_monomial ξ).of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv
      le_rfl).norm.continuousOn
  refine ⟨max Mm 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hnx : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  set w : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hxw : ‖x‖ • w = x := by
    simp only [w, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖x‖ hnx.ne')
  have hA_eq : monomial ξ ∘ A = fun y ↦ ‖x‖ ^ (∑ i : Fin n, ξ i) • monomial ξ y := by
    funext y; exact monomial_smul ξ ‖x‖ y
  have h1 : iteratedFDeriv ℝ r (monomial ξ ∘ A) w =
      (iteratedFDeriv ℝ r (monomial ξ) x).compContinuousLinearMap
        fun _ ↦ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    have hcomp :=
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).iteratedFDeriv_comp_right
        (contDiff_monomial ξ) w (by simp : (r : WithTop ℕ∞) ≤ ∞)
    have hAw : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) w = x := hxw
    simpa [hAw] using hcomp
  have h2 : iteratedFDeriv ℝ r (fun y ↦ ‖x‖ ^ (∑ i : Fin n, ξ i) • monomial ξ y) w =
      (‖x‖ ^ (∑ i : Fin n, ξ i)) • iteratedFDeriv ℝ r (monomial ξ) w := by
    have hsmul_clm : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (‖x‖ ^ (∑ i : Fin n, ξ i))) ∘ monomial ξ =
        fun y ↦ (‖x‖ ^ (∑ i : Fin n, ξ i)) • monomial ξ y := by
      funext y; simp [mul_comm]
    rw [← hsmul_clm, ContinuousLinearMap.iteratedFDeriv_comp_left _
      (contDiff_monomial ξ).contDiffAt (by simp : (r : WithTop ℕ∞) ≤ ∞)]
    ext v; simp [mul_comm]
  have hnormL := norm_compContinuousLinearMap_smul hnx (iteratedFDeriv ℝ r (monomial ξ) x)
  have hnorm_eq : ‖x‖ ^ r * ‖iteratedFDeriv ℝ r (monomial ξ) x‖ =
      ‖x‖ ^ (∑ i : Fin n, ξ i) * ‖iteratedFDeriv ℝ r (monomial ξ) w‖ := by
    rw [← hnormL, ← h1, hA_eq, h2, norm_smul, Real.norm_of_nonneg (pow_nonneg hnx.le _)]
  have hw_sph : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hnx, inv_mul_cancel₀ hnx.ne']
  have hw_le : ‖iteratedFDeriv ℝ r (monomial ξ) w‖ ≤ max Mm 0 + 1 := by
    have := hMm w hw_sph
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    linarith [le_max_left Mm 0]
  have hpow_ne : ‖x‖ ^ r ≠ 0 := pow_ne_zero r hnx.ne'
  have hexp : ‖x‖ ^ (∑ i : Fin n, ξ i) / ‖x‖ ^ r = ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) - (r : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast ‖x‖ (∑ i : Fin n, ξ i),
      ← Real.rpow_natCast ‖x‖ r, ← Real.rpow_neg hnx.le, ← Real.rpow_add hnx]
    rfl
  calc ‖iteratedFDeriv ℝ r (monomial ξ) x‖
      = (‖x‖ ^ r * ‖iteratedFDeriv ℝ r (monomial ξ) x‖) / ‖x‖ ^ r := by field_simp [hpow_ne]
    _ = (‖x‖ ^ (∑ i : Fin n, ξ i) * ‖iteratedFDeriv ℝ r (monomial ξ) w‖) / ‖x‖ ^ r := by
        rw [hnorm_eq]
    _ = ‖iteratedFDeriv ℝ r (monomial ξ) w‖ * (‖x‖ ^ (∑ i : Fin n, ξ i) / ‖x‖ ^ r) := by ring
    _ = ‖iteratedFDeriv ℝ r (monomial ξ) w‖ * ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) - (r : ℝ)) := by
        rw [hexp]
    _ ≤ (max Mm 0 + 1) * ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) - (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hw_le (Real.rpow_nonneg hnx.le _)

/-- Independence of `W_N(ξ, k) * (2π k_j)^{-N}` from `N` for all `N > s.δ + |ξ|₁` and `k ≠ 0`. -/
theorem spectralWeight_div_pow_succ (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    {N : ℕ} (hN : s.δ + (∑ i : Fin n, ξ i : ℕ) < N) {k : Fin n → ℤ} (hk : k ≠ 0) :
    spectralWeight s ξ (N + 1) k *
        ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ (N + 1))⁻¹ =
      spectralWeight s ξ N k *
        ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
  set j := maxCoord k s.n_pos
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialCutoff n y * (s y * monomial ξ y)
  have hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u :=
    contDiff_radialCutoff_mul_kernel_monomial s ξ
  let f : EuclideanSpace ℝ (Fin n) → ℝ := partialDerivPow j N u
  have hf_cd : ContDiff ℝ 1 f := contDiff_partialDerivPow hu_cd j N (by simp)
  have hf_int0 : Integrable (iteratedFDeriv ℝ 0 f) volume := by
    have h0 := integrable_partialDerivPow_cutoff_kernel_monomial s ξ j hN
    refine h0.norm.mono' (hf_cd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_iteratedFDeriv_zero]
  have hf_int1 : Integrable (iteratedFDeriv ℝ 1 f) volume := by
    have hcont : Continuous (iteratedFDeriv ℝ 1 f) := hf_cd.continuous_iteratedFDeriv le_rfl
    have hball : IntegrableOn (iteratedFDeriv ℝ 1 f) (Metric.closedBall 0 2) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)
    choose Cs hCs_pos hCs using exists_bound_norm_iteratedFDeriv_kernel s
    choose Cm hCm_pos hCm using exists_bound_norm_iteratedFDeriv_monomial ξ
    set Ctot : ℝ := (n : ℝ) * ∑ l ∈ Finset.range (N + 2),
      ((N + 1).choose l : ℝ) * Cs l * Cm (N + 1 - l)
    have hext : IntegrableOn (iteratedFDeriv ℝ 1 f)
        {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} volume := by
      have hα_lt :
          s.δ + ((∑ i : Fin n, ξ i : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) - (n : ℝ) < -(n : ℝ) := by
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        linarith
      have hdom := (integrableOn_exterior_norm_rpow s.n_pos zero_lt_one hα_lt).const_mul Ctot
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem
        (isOpen_lt continuous_const continuous_norm).measurableSet] with x hx
      have hx1 : (1 : ℝ) < ‖x‖ := hx
      have hnx : 0 < ‖x‖ := zero_lt_one.trans hx1
      have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
      have hfd_le : ‖iteratedFDeriv ℝ 1 f x‖ ≤ (n : ℝ) * ‖iteratedFDeriv ℝ (N + 1) u x‖ := by
        have h1 := TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hf_cd x
        have hsum_eq : ∑ r : Fin 1 → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) f x‖ =
            ∑ l : Fin n, ‖TauCeti.coordinateDeriv (l :: List.replicate N j) u x‖ := by
          refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun r ↦ ?_
          have hof : List.ofFn r = [r 0] := by simp
          rw [hof]
          change ‖TauCeti.coordinateDeriv [r 0] (partialDerivPow j N u) x‖ =
            ‖TauCeti.coordinateDeriv (r 0 :: List.replicate N j) u x‖
          rw [partialDerivPow_def, ← TauCeti.coordinateDeriv_append]
          rfl
        rw [hsum_eq] at h1
        refine h1.trans ?_
        have hterm : ∀ l : Fin n,
            ‖TauCeti.coordinateDeriv (l :: List.replicate N j) u x‖ ≤
              ‖iteratedFDeriv ℝ (N + 1) u x‖ := fun l ↦ by
          have hle := TauCeti.norm_coordinateDeriv_le (l :: List.replicate N j)
            (hu_cd.of_le (by simp)) x
          have hlen : (l :: List.replicate N j).length = N + 1 := by simp
          rwa [hlen] at hle
        calc ∑ l : Fin n, ‖TauCeti.coordinateDeriv (l :: List.replicate N j) u x‖
            ≤ ∑ _l : Fin n, ‖iteratedFDeriv ℝ (N + 1) u x‖ := Finset.sum_le_sum fun l _ ↦ hterm l
          _ = (n : ℝ) * ‖iteratedFDeriv ℝ (N + 1) u x‖ := by simp
      have hev : u =ᶠ[𝓝 x] fun y ↦ s y * monomial ξ y := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx1] with y hy
        simp [u, radialCutoff_eq_one_of_one_le_norm hy.le]
      have hu_eq : iteratedFDeriv ℝ (N + 1) u x =
          iteratedFDeriv ℝ (N + 1) (fun y ↦ s y * monomial ξ y) x :=
        (Filter.EventuallyEq.iteratedFDeriv ℝ hev (N + 1)).eq_of_nhds
      have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
      have hle_mul := norm_iteratedFDerivWithin_mul_le (s.contDiffOn_compl_zero.of_le (by simp))
        ((contDiff_monomial ξ).of_le (by simp)).contDiffOn hopen.uniqueDiffOn
        (Set.mem_compl_singleton_iff.2 hx0) (n := N + 1) le_rfl
      rw [iteratedFDerivWithin_of_isOpen (N + 1) hopen
        (Set.mem_compl_singleton_iff.2 hx0)] at hle_mul
      refine hfd_le.trans ?_
      rw [hu_eq]
      refine (mul_le_mul_of_nonneg_left hle_mul (Nat.cast_nonneg n)).trans ?_
      rw [show Ctot * ‖x‖ ^ (s.δ + (∑ i : Fin n, ξ i : ℕ) - (N + 1 : ℕ) - n) =
          (n : ℝ) * ∑ l ∈ Finset.range (N + 2),
            ((N + 1).choose l : ℝ) * Cs l * Cm (N + 1 - l) *
              ‖x‖ ^ (s.δ + (∑ i : Fin n, ξ i : ℕ) - (N + 1 : ℕ) - n) by
        simp only [Ctot, Finset.sum_mul, mul_assoc]]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) (Nat.cast_nonneg n)
      have hl_le : l ≤ N + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [iteratedFDerivWithin_of_isOpen l hopen (Set.mem_compl_singleton_iff.2 hx0),
        iteratedFDerivWithin_of_isOpen (N + 1 - l) hopen (Set.mem_compl_singleton_iff.2 hx0)]
      have h1 := hCs l x hx0
      have h2 := hCm (N + 1 - l) x hx1.le
      have hnn1 : 0 ≤ ((N + 1).choose l : ℝ) * (Cs l * ‖x‖ ^ (s.δ - n - l)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCs_pos l).le (Real.rpow_nonneg hnx.le _))
      calc ((N + 1).choose l : ℝ) * ‖iteratedFDeriv ℝ l (s : EuclideanSpace ℝ (Fin n) → ℝ) x‖ *
              ‖iteratedFDeriv ℝ (N + 1 - l) (monomial ξ) x‖
          ≤ ((N + 1).choose l : ℝ) * (Cs l * ‖x‖ ^ (s.δ - n - l)) *
              (Cm (N + 1 - l) * ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) - ((N + 1 - l : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) hnn1
        _ = ((N + 1).choose l : ℝ) * Cs l * Cm (N + 1 - l) *
              (‖x‖ ^ (s.δ - n - l) * ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) - ((N + 1 - l : ℕ) : ℝ))) := by
            ring
        _ = ((N + 1).choose l : ℝ) * Cs l * Cm (N + 1 - l) *
              ‖x‖ ^ (s.δ + (∑ i : Fin n, ξ i : ℕ) - (N + 1 : ℕ) - n) := by
            rw [← Real.rpow_add hnx, Nat.cast_sub hl_le]
            congr 2
            push_cast
            ring
    have hunion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 ∪
        {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} = Set.univ := by
      ext x
      simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      by_cases h : ‖x‖ ≤ 2
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rw [← integrableOn_univ, ← hunion]
    exact hball.union hext
  have hf_int : ∀ m ≤ 1, Integrable (iteratedFDeriv ℝ m f) volume := fun m hm ↦ by
    interval_cases m
    · exact hf_int0
    · exact hf_int1
  have hkj : (EuclideanSpace.intPoint k) j ≠ 0 := by
    rw [EuclideanSpace.intPoint_apply]
    exact Int.cast_ne_zero.2 (maxCoord_apply_ne_zero hk s.n_pos)
  have hibp := fourier_ofReal_eq_ibp (f := f) j 1 hf_cd hf_int (EuclideanSpace.intPoint k) hkj
  have hpartial : partialDerivPow j 1 f = partialDerivPow j (N + 1) u := by
    rw [show f = partialDerivPow j N u from rfl, ← partialDerivPow_add_order, add_comm]
  rw [hpartial, pow_one] at hibp
  rw [spectralWeight_def, spectralWeight_def]
  change (-Complex.I) ^ (N + 1) *
      𝓕 (fun x ↦ ((partialDerivPow j (N + 1) u x : ℝ) : ℂ)) (EuclideanSpace.intPoint k) *
      ((2 * Real.pi * (k j : ℝ) : ℂ) ^ (N + 1))⁻¹ =
    (-Complex.I) ^ N * 𝓕 (fun x ↦ ((f x : ℝ) : ℂ)) (EuclideanSpace.intPoint k) *
      ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹
  rw [hibp, EuclideanSpace.intPoint_apply, pow_succ, pow_succ, mul_inv]
  ring

/-- Independence of `W_N(ξ, k) * (2π k_j)^{-N}` from the choice of `N > s.δ + |ξ|₁`. -/
theorem spectralWeight_div_pow_eq_of_gt (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    {N₁ N₂ : ℕ} (hN₁ : s.δ + (∑ i : Fin n, ξ i : ℕ) < N₁)
    (hN₂ : s.δ + (∑ i : Fin n, ξ i : ℕ) < N₂) {k : Fin n → ℤ} (hk : k ≠ 0) :
    spectralWeight s ξ N₁ k *
        ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N₁)⁻¹ =
      spectralWeight s ξ N₂ k *
        ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N₂)⁻¹ := by
  have hle : ∀ a b : ℕ, s.δ + (∑ i : Fin n, ξ i : ℕ) < a → a ≤ b →
      spectralWeight s ξ b k *
          ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ b)⁻¹ =
        spectralWeight s ξ a k *
          ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ a)⁻¹ := by
    intro a b ha hab
    induction hab with
    | refl => rfl
    | @step m hma ih =>
      have hm : s.δ + (∑ i : Fin n, ξ i : ℕ) < (m : ℝ) :=
        lt_of_lt_of_le ha (by exact_mod_cast hma)
      rw [spectralWeight_div_pow_succ s ξ hm hk, ih]
  rcases le_total N₁ N₂ with h | h
  · exact (hle N₁ N₂ hN₁ h).symm
  · exact hle N₂ N₁ hN₂ h

/-- Summability of `W_N(ξ, k) * (2π k_j)^{-N}` over `k ∈ ℤⁿ \ {0}` for `N > n`. -/
theorem summable_spectralWeight_div_pow (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    {N : ℕ} (hN_dim : n < N) :
    Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦
      spectralWeight s ξ N k.1 *
        ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
  obtain ⟨M, _, hM⟩ := exists_uniform_bound_spectralWeight s ξ N
  have hsup := EuclideanSpace.summable_sup_abs_pow_inv_compl_zero hN_dim
  refine Summable.of_norm_bounded (hsup.mul_left (M * ((2 * Real.pi) ^ N)⁻¹)) fun k ↦ ?_
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
    mul_pow, mul_inv]
  have habs_eq : |(k.1 (maxCoord k.1 s.n_pos) : ℝ)| =
      ((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) := by
    rw [← natAbs_maxCoord k.1 s.n_pos, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs_eq]
  have h1 := hM k.1
  have hinv_nn : 0 ≤ ((2 * Real.pi) ^ N)⁻¹ *
      (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹ := by positivity
  calc ‖spectralWeight s ξ N k.1‖ *
        (((2 * Real.pi) ^ N)⁻¹ *
          (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹)
      ≤ M * (((2 * Real.pi) ^ N)⁻¹ *
          (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 hinv_nn
    _ = M * ((2 * Real.pi) ^ N)⁻¹ *
          (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹ := by ring

/-- Complex conjugate symmetry of `W_N(ξ, k) * (2π k_j)^{-N}` under `k ↦ -k`. -/
theorem spectralWeight_div_pow_neg (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ)
    (k : Fin n → ℤ) :
    spectralWeight s ξ N (-k) *
        ((2 * Real.pi * ((-k) (maxCoord (-k) s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ =
      starRingEnd ℂ (spectralWeight s ξ N k *
        ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N)⁻¹) := by
  set j := maxCoord k s.n_pos
  have hj : maxCoord (-k) s.n_pos = j := maxCoord_neg k s.n_pos
  rw [spectralWeight_def, spectralWeight_def, hj]
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    partialDerivPow j N (fun y ↦ radialCutoff n y * (s y * monomial ξ y))
  have hF_neg : 𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint (-k)) =
      starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint k)) := by
    rw [EuclideanSpace.intPoint_neg, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Real.fourierChar_apply, ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_I]
    push_cast
    ring
  change (-Complex.I) ^ N * 𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint (-k)) *
      ((2 * Real.pi * ((-k) j : ℝ) : ℂ) ^ N)⁻¹ =
    starRingEnd ℂ ((-Complex.I) ^ N * 𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint k) *
      ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹)
  rw [hF_neg]
  simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg, map_mul, map_inv₀, map_pow, map_neg,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat, neg_neg]
  set z : ℂ := ((k j : ℝ) : ℂ)
  have hpow1 : (2 * (Real.pi : ℂ) * -z) ^ N =
      (-1 : ℂ) ^ N * (2 * (Real.pi : ℂ) * z) ^ N := by
    rw [show (2 * (Real.pi : ℂ) * -z) = (-1 : ℂ) * (2 * (Real.pi : ℂ) * z) by ring, mul_pow]
  have hpow2 : (-Complex.I) ^ N = (-1 : ℂ) ^ N * Complex.I ^ N := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hinv_neg1 : ((-1 : ℂ) ^ N)⁻¹ = (-1 : ℂ) ^ N := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [hpow1, mul_inv, hinv_neg1, hpow2]
  have hsq : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℂ) ^ N * Complex.I ^ N *
        (starRingEnd ℂ) (𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint k)) *
        ((-1 : ℂ) ^ N * ((2 * (Real.pi : ℂ) * z) ^ N)⁻¹)
      = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * Complex.I ^ N *
          (starRingEnd ℂ) (𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint k)) *
          ((2 * (Real.pi : ℂ) * z) ^ N)⁻¹ := by ring
    _ = Complex.I ^ N * (starRingEnd ℂ) (𝓕 (fun x ↦ (g x : ℂ)) (EuclideanSpace.intPoint k)) *
          ((2 * (Real.pi : ℂ) * z) ^ N)⁻¹ := by rw [hsq, one_mul]

/-- Second quadrature limit constant `c₂(ξ) = ∑_{k ≠ 0} W(ξ, k) (2π k_j)^{-N}`, defined using
the canonical order `canonicalIBPOrder s ξ` and therefore independent of `g`, `p`, and `N`. -/
def quadratureConst2 (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) : ℝ :=
  (∑' k : {k : Fin n → ℤ // k ≠ 0},
    spectralWeight s ξ (canonicalIBPOrder s ξ) k.1 *
      ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ (canonicalIBPOrder s ξ))⁻¹).re

theorem quadratureConst2_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    quadratureConst2 s ξ =
      (∑' k : {k : Fin n → ℤ // k ≠ 0},
        spectralWeight s ξ (canonicalIBPOrder s ξ) k.1 *
          ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^
            (canonicalIBPOrder s ξ))⁻¹).re := by
  rfl

/-- As a complex number, `(quadratureConst2 s ξ : ℂ)` equals the exact spectral sum
`∑_{k ≠ 0} W_N(ξ, k) * (2π k_j)^{-N}` for every `N > s.δ + |ξ|₁` (in particular, the spectral
sum is purely real and independent of `N`). -/
theorem ofReal_quadratureConst2_eq_tsum (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    {N : ℕ} (hN_deg : s.δ + (∑ i : Fin n, ξ i : ℕ) < N) :
    (quadratureConst2 s ξ : ℂ) =
      ∑' k : {k : Fin n → ℤ // k ≠ 0},
        spectralWeight s ξ N k.1 *
          ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
  have hN₀ := lt_canonicalIBPOrder s ξ
  have hN₀_deg : s.δ + (∑ i : Fin n, ξ i : ℕ) < (canonicalIBPOrder s ξ : ℝ) := by
    linarith [le_max_left (1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ)]
  let S : ℂ := ∑' k : {k : Fin n → ℤ // k ≠ 0},
    spectralWeight s ξ N k.1 *
      ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹
  have hS_eq :
      (∑' k : {k : Fin n → ℤ // k ≠ 0},
        spectralWeight s ξ (canonicalIBPOrder s ξ) k.1 *
          ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ (canonicalIBPOrder s ξ))⁻¹) =
        S := by
    refine tsum_congr fun k ↦ ?_
    exact spectralWeight_div_pow_eq_of_gt s ξ hN₀_deg hN_deg k.2
  have hS_real : starRingEnd ℂ S = S := by
    let e : {k : Fin n → ℤ // k ≠ 0} ≃ {k : Fin n → ℤ // k ≠ 0} :=
      { toFun := fun k ↦ ⟨-k.1, neg_ne_zero.2 k.2⟩
        invFun := fun k ↦ ⟨-k.1, neg_ne_zero.2 k.2⟩
        left_inv := fun k ↦ Subtype.ext (neg_neg k.1)
        right_inv := fun k ↦ Subtype.ext (neg_neg k.1) }
    calc starRingEnd ℂ S
        = ∑' k : {k : Fin n → ℤ // k ≠ 0},
            starRingEnd ℂ (spectralWeight s ξ N k.1 *
              ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹) :=
          Complex.conj_tsum _
      _ = ∑' k : {k : Fin n → ℤ // k ≠ 0},
            spectralWeight s ξ N (e k).1 *
              ((2 * Real.pi * ((e k).1 (maxCoord (e k).1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
          refine tsum_congr fun k ↦ (spectralWeight_div_pow_neg s ξ N k.1).symm
      _ = S := e.tsum_eq (fun k : {k : Fin n → ℤ // k ≠ 0} ↦
            spectralWeight s ξ N k.1 *
              ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹)
  rw [quadratureConst2_def, hS_eq]
  exact Complex.conj_eq_iff_re.1 hS_real

/-- Quadrature limit constant `c(ξ) = c₁(ξ) - c₂(ξ) ∈ ℝ`, depending only on the weakly singular
kernel `s` and the multi-index `ξ`. -/
def quadratureConst (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) : ℝ :=
  quadratureConst1 s ξ - quadratureConst2 s ξ

theorem quadratureConst_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    quadratureConst s ξ = quadratureConst1 s ξ - quadratureConst2 s ξ := by
  rfl

end SpectralWeights

end Papers.arxiv_2208_09753

end
