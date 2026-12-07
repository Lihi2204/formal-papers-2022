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

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2208_03001.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Geometric Electric Fields, Analytic-to-Harmonic Lifting, and Single-Wire Biot-Savart Fields

This module formalizes Section 7's general result on the geometric electric field
`E_geom = -∇V_geom` (`mainclean.tex:533-537`) together with the `ℝ² ≃ₗᵢ[ℝ] ℂ`
holomorphic-to-harmonic lifting infrastructure and the complex Biot-Savart identities for a single
straight current-carrying wire (`mainclean.tex:543-576`).

## Main declarations

* `Papers.arxiv_2208_03001.e2ToComplex`, `complexToConjVecCLM`, `proj01CLM`, `lift2To3CLM`,
  `harmonicAt_conj_of_analyticAt`, `cauchyRiemann_partialDerivs`, `harmonicAt_comp_proj01`,
  `norm_sq_partialDeriv_unitVec`: `ℝ² ↔ ℂ` complex-analytic lifting and unit-vector derivative
  identities shared by the waveguide and cube-trap constructions.
* `Papers.arxiv_2208_03001.geomElectricField`, `geomElectricField_curl_zero`,
  `geomElectricField_non_divFree_witness`: the geometric electric field `E_geom = -∇V_geom` is
  curl-free on `{x | B x ≠ 0}` for `C³` `B` but need not be divergence-free.
* `Papers.arxiv_2208_03001.singleWireField_complex_eq`, `singleWireField_harmonicAt`,
  `singleWireField_div_zero`: complex holomorphic representation, harmonicity, and
  divergence-freeness of a straight-wire Biot-Savart magnetic field away from the wire.

## Source correspondence

Corresponds to Section 7 (`mainclean.tex:533-537`, `543-576`) of `arXiv:2208.03001v2`.

## Formalization Notes

None for the geometric electric field or straight-wire Biot-Savart identities.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace Laplacian
open scoped Topology

/-! ### 1. Complex Plane / `ℝ²` / `ℝ³` Bridges & Analytic-to-Harmonic Lifting -/

section LiftingHelpers

/-- Linear isometry equivalence between `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) and `ℂ`. -/
noncomputable def e2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := (p 0 : ℂ) + Complex.I * (p 1 : ℂ)
  invFun z := !₂[z.re, z.im]
  map_add' p q := by simp only [PiLp.add_apply, Complex.ofReal_add]; ring
  map_smul' c p := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring
  left_inv p := by
    ext i; fin_cases i
    · change ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)).re = p 0; simp
    · change ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)).im = p 1; simp
  right_inv z := by
    apply Complex.ext
    · change (z.re : ℂ).re + (Complex.I * (z.im : ℂ)).re = z.re; simp
    · change (z.re : ℂ).im + (Complex.I * (z.im : ℂ)).im = z.im; simp
  norm_map' p := by
    have h1 : ‖(p 0 : ℂ) + Complex.I * (p 1 : ℂ)‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      ring
    have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    calc ‖(p 0 : ℂ) + Complex.I * (p 1 : ℂ)‖
        = Real.sqrt (‖(p 0 : ℂ) + Complex.I * (p 1 : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖p‖ ^ 2) := by rw [h1, h2]
      _ = ‖p‖ := Real.sqrt_sq (norm_nonneg p)

theorem e2ToComplex_def (p : EuclideanSpace ℝ (Fin 2)) :
    e2ToComplex p = (p 0 : ℂ) + Complex.I * (p 1 : ℂ) := by rfl

@[simp]
theorem e2ToComplex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    e2ToComplex p = (p 0 : ℂ) + Complex.I * (p 1 : ℂ) := by rfl

theorem e2ToComplex_basis0 :
    e2ToComplex (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
  simp [e2ToComplex_apply, EuclideanSpace.basisFun_apply]

theorem e2ToComplex_basis1 :
    e2ToComplex (EuclideanSpace.basisFun (Fin 2) ℝ 1) = Complex.I := by
  simp [e2ToComplex_apply, EuclideanSpace.basisFun_apply]

/-- Continuous `ℝ`-linear map extracting `(Re z, -Im z)` from `z : ℂ`. -/
noncomputable def complexToConjVecCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then Complex.reCLM else -Complex.imCLM)

@[simp]
theorem complexToConjVecCLM_apply (z : ℂ) :
    complexToConjVecCLM z = !₂[z.re, -z.im] := by
  ext i; fin_cases i <;> simp [complexToConjVecCLM]

/-- Projection `(x 0, x 1)` from `ℝ³` to `ℝ²`. -/
noncomputable def proj01CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
      else EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

@[simp]
theorem proj01CLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    proj01CLM x = !₂[x 0, x 1] := by
  ext i; fin_cases i <;> simp [proj01CLM]

theorem proj01CLM_basis (k : Fin 3) :
    proj01CLM (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      if k = 2 then 0
      else EuclideanSpace.basisFun (Fin 2) ℝ (if k = 0 then 0 else 1) := by
  ext i; fin_cases k <;> fin_cases i <;> simp [proj01CLM, EuclideanSpace.basisFun_apply]

/-- Embedding `(u 0, u 1, 0)` from `ℝ²` into `ℝ³`. -/
noncomputable def lift2To3CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      match i with
      | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      | 1 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      | 2 => 0)

@[simp]
theorem lift2To3CLM_apply (u : EuclideanSpace ℝ (Fin 2)) :
    lift2To3CLM u = !₂[u 0, u 1, 0] := by
  ext i; fin_cases i <;> simp [lift2To3CLM]

/-- Analyticity on `ℂ` transfers harmonicity to the conjugate-paired `ℝ²` vector field
`p ↦ !₂[(f (e2ToComplex p)).re, -(f (e2ToComplex p)).im]`. -/
theorem harmonicAt_conj_of_analyticAt {f : ℂ → ℂ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : AnalyticAt ℂ f (e2ToComplex p)) :
    HarmonicAt (fun q ↦ !₂[(f (e2ToComplex q)).re, -(f (e2ToComplex q)).im]) p := by
  have heq : (fun q ↦ !₂[(f (e2ToComplex q)).re, -(f (e2ToComplex q)).im]) =
      complexToConjVecCLM ∘ (f ∘ e2ToComplex) := by
    ext q i; simp
  rw [heq]
  have hf_harm : HarmonicAt (f ∘ e2ToComplex) p :=
    (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff e2ToComplex).2 hf.harmonicAt
  exact hf_harm.comp_CLM complexToConjVecCLM

/-- Cauchy-Riemann partial derivatives and divergence-freeness for
`b p = !₂[(f (e2ToComplex p)).re, -(f (e2ToComplex p)).im]`. -/
theorem cauchyRiemann_partialDerivs {f : ℂ → ℂ} {f' : ℂ}
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : HasDerivAt f f' (e2ToComplex p))
    (hb : b =ᶠ[𝓝 p] fun q ↦ !₂[(f (e2ToComplex q)).re, -(f (e2ToComplex q)).im]) :
    partialDeriv 0 b p = !₂[f'.re, -f'.im] ∧
    partialDeriv 1 b p = !₂[-f'.im, -f'.re] ∧
    partialDeriv 0 b p 0 + partialDeriv 1 b p 1 = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := e2ToComplex.toContinuousLinearEquiv
  have hinner := (hf.hasFDerivAt.restrictScalars ℝ).comp p L.hasFDerivAt
  have hcomp := complexToConjVecCLM.hasFDerivAt.comp p hinner
  have hb' : b =ᶠ[𝓝 p] fun q ↦ complexToConjVecCLM (f (e2ToComplex q)) :=
    hb.mono fun q hq ↦ by rw [hq]; ext i; simp
  have hfd := (Filter.EventuallyEq.fderiv_eq hb').trans hcomp.fderiv
  have hp0 : partialDeriv 0 b p = !₂[f'.re, -f'.im] := by
    rw [partialDeriv_def, hfd]
    simp [ContinuousLinearMap.comp_apply, L]
  have hp1 : partialDeriv 1 b p = !₂[-f'.im, -f'.re] := by
    rw [partialDeriv_def, hfd]
    simp [ContinuousLinearMap.comp_apply, L]
  refine ⟨hp0, hp1, ?_⟩
  rw [hp0, hp1]; simp

/-- Lifting a 2D harmonic function along `proj01CLM` (`x ↦ !₂[x 0, x 1]`) preserves
`HarmonicAt` on `ℝ³`. -/
theorem harmonicAt_comp_proj01 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : HarmonicAt g (proj01CLM x)) : HarmonicAt (fun y ↦ g (proj01CLM y)) x := by
  have hcd : ContDiffAt ℝ 2 (g ∘ proj01CLM) x := hg.1.comp x proj01CLM.contDiff.contDiffAt
  refine ⟨hcd, ?_⟩
  have hev_h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ (g ∘ proj01CLM)) y :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt one_ne_zero
  have hev_g : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ g) (proj01CLM y) :=
    (proj01CLM.continuous.continuousAt.eventually
      ((hg.1.fderiv_right (m := 1) (by norm_num)).eventually (by simp))).mono fun y hy ↦
        hy.differentiableAt one_ne_zero
  have hev_gd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (proj01CLM y) :=
    (proj01CLM.continuous.continuousAt.eventually (hg.1.eventually (by simp))).mono fun y hy ↦
      hy.differentiableAt two_ne_zero
  have hev_zero : ∀ᶠ y in 𝓝 x, Δ g (proj01CLM y) = 0 :=
    proj01CLM.continuous.continuousAt.eventually hg.2
  filter_upwards [hev_h, hev_g, hev_gd.eventually_nhds, hev_zero] with
      y hy_h hy_g hy_gd_nhds hy_z
  have hbasis : Δ (g ∘ proj01CLM) y =
      ∑ k : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (g ∘ proj01CLM) z
        (EuclideanSpace.basisFun (Fin 3) ℝ k)) y (EuclideanSpace.basisFun (Fin 3) ℝ k) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hy_h
  have hfg_near : (fun z ↦ fderiv ℝ (g ∘ proj01CLM) z) =ᶠ[𝓝 y]
      fun z ↦ (fderiv ℝ g (proj01CLM z)).comp proj01CLM := by
    filter_upwards [hy_gd_nhds] with z hzd
    exact (hzd.hasFDerivAt.comp z proj01CLM.hasFDerivAt).fderiv
  have hvk2 : proj01CLM (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    rw [proj01CLM_basis]; simp
  have hterm (k : Fin 3) :
      fderiv ℝ (fun z ↦ fderiv ℝ (g ∘ proj01CLM) z (EuclideanSpace.basisFun (Fin 3) ℝ k)) y
        (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      if k = 2 then 0
      else fderiv ℝ (fun w ↦ fderiv ℝ g w
        (proj01CLM (EuclideanSpace.basisFun (Fin 3) ℝ k))) (proj01CLM y)
          (proj01CLM (EuclideanSpace.basisFun (Fin 3) ℝ k)) := by
    let vk := proj01CLM (EuclideanSpace.basisFun (Fin 3) ℝ k)
    have hfun : (fun z ↦ fderiv ℝ (g ∘ proj01CLM) z (EuclideanSpace.basisFun (Fin 3) ℝ k)) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ g (proj01CLM z) vk :=
      hfg_near.mono fun z hz ↦ by simp [hz, vk]
    rw [Filter.EventuallyEq.fderiv_eq hfun]
    have houter : HasFDerivAt (fun w ↦ fderiv ℝ g w vk)
        ((ContinuousLinearMap.apply ℝ F vk).comp (fderiv ℝ (fderiv ℝ g) (proj01CLM y)))
        (proj01CLM y) :=
      (ContinuousLinearMap.apply ℝ F vk).hasFDerivAt.comp (proj01CLM y) hy_g.hasFDerivAt
    change fderiv ℝ ((fun w ↦ fderiv ℝ g w vk) ∘ proj01CLM) y
        (EuclideanSpace.basisFun (Fin 3) ℝ k) = _
    rw [(houter.comp y proj01CLM.hasFDerivAt).fderiv]
    by_cases hk : k = 2
    · subst hk
      simp only [↓reduceIte, ContinuousLinearMap.comp_apply, vk, hvk2, map_zero]
    · simp only [hk, ↓reduceIte, ContinuousLinearMap.comp_apply]
      change ((ContinuousLinearMap.apply ℝ F vk).comp (fderiv ℝ (fderiv ℝ g) (proj01CLM y))) vk = _
      rw [← houter.fderiv]
  change Δ (g ∘ proj01CLM) y = 0
  rw [hbasis, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, proj01CLM_basis]
  have hΔg := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hy_g
  rw [Fin.sum_univ_two] at hΔg
  change Δ g (proj01CLM y) = 0 at hy_z
  rw [← hy_z, hΔg]

/-- Exact algebraic formula for `‖∂ᵢ (unitVec ∘ B) R‖²` when `B` is differentiable at `R`
and `B R ≠ 0`: `(‖∂ᵢ B R‖² ‖B R‖² - ⟨B R, ∂ᵢ B R⟩²) / ‖B R‖⁴`. -/
theorem norm_sq_partialDeriv_unitVec {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {R : EuclideanSpace ℝ (Fin d)}
    (hB : DifferentiableAt ℝ B R) (hBx : B R ≠ 0) (i : Fin d) :
    ‖partialDeriv i (fun x ↦ unitVec (B x)) R‖ ^ 2 =
      (‖partialDeriv i B R‖ ^ 2 * ‖B R‖ ^ 2 - ⟪B R, partialDeriv i B R⟫_ℝ ^ 2) /
        ‖B R‖ ^ 4 := by
  have hnorm_pos : 0 < ‖B R‖ := norm_pos_iff.mpr hBx
  have hq : HasFDerivAt (fun x ↦ ‖B x‖ ^ 2)
      (2 • (innerSL ℝ (B R)).comp (fderiv ℝ B R)) R := hB.hasFDerivAt.norm_sq
  have hq_pos : 0 < ‖B R‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hinv_norm : HasFDerivAt (fun x ↦ ‖B x‖⁻¹)
      ((-(‖B R‖ ^ 3)⁻¹) • (innerSL ℝ (B R)).comp (fderiv ℝ B R)) R := by
    have hd1 := (Real.hasDerivAt_sqrt hq_pos.ne').inv (Real.sqrt_pos.mpr hq_pos).ne'
    have hval : -(1 / (2 * Real.sqrt (‖B R‖ ^ 2))) / Real.sqrt (‖B R‖ ^ 2) ^ 2 =
        -(2 * ‖B R‖ * ‖B R‖ ^ 2)⁻¹ := by
      rw [Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne']
    have hcomp := (hval ▸ hd1).comp_hasFDerivAt R hq
    have hfn : (fun x ↦ (Real.sqrt (‖B x‖ ^ 2))⁻¹) = fun x ↦ ‖B x‖⁻¹ :=
      funext fun x ↦ by simp [Real.sqrt_sq (norm_nonneg (B x))]
    have hsc : (-(2 * ‖B R‖ * ‖B R‖ ^ 2)⁻¹) • (2 • (innerSL ℝ (B R)).comp (fderiv ℝ B R)) =
        (-(‖B R‖ ^ 3)⁻¹) • (innerSL ℝ (B R)).comp (fderiv ℝ B R) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; congr 1
      field_simp [hnorm_pos.ne']; ring
    exact hfn ▸ hsc ▸ hcomp
  have hunit_d : HasFDerivAt (fun x ↦ unitVec (B x))
      (‖B R‖⁻¹ • fderiv ℝ B R + ContinuousLinearMap.smulRight
        ((-(‖B R‖ ^ 3)⁻¹) • (innerSL ℝ (B R)).comp (fderiv ℝ B R)) (B R)) R := by
    have hfn : (fun x ↦ unitVec (B x)) = fun x ↦ ‖B x‖⁻¹ • B x := funext fun x ↦ unitVec_def (B x)
    rw [hfn]; exact hinv_norm.smul hB.hasFDerivAt
  rw [partialDeriv_def, hunit_d.fderiv]
  set dB := partialDeriv i B R
  have hdB : fderiv ℝ B R (EuclideanSpace.basisFun (Fin d) ℝ i) = dB :=
    (partialDeriv_def i B R).symm
  have hvec : (‖B R‖⁻¹ • fderiv ℝ B R + ContinuousLinearMap.smulRight
        ((-(‖B R‖ ^ 3)⁻¹) • (innerSL ℝ (B R)).comp (fderiv ℝ B R)) (B R))
        (EuclideanSpace.basisFun (Fin d) ℝ i) =
      ‖B R‖⁻¹ • dB + (-(‖B R‖ ^ 3)⁻¹ * ⟪B R, dB⟫_ℝ) • B R := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, hdB, smul_eq_mul]
  rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm dB (B R)]
  field_simp [hnorm_pos.ne']; ring

end LiftingHelpers

/-! ### 2. Curl-Free vs Non-Divergence-Free Geometric Electric Field (§7, lines 533–537) -/

section GeometricElectricField

/-- The geometric electric field `E_geom(R) = -∇ V_geom(R)` (`mainclean.tex:534`). -/
noncomputable def geomElectricField {d : ℕ} (coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ -partialDeriv i (geomScalarPotentialBloch coeff B) R)

theorem geomElectricField_def {d : ℕ} (coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) :
    geomElectricField coeff B R =
      WithLp.toLp 2 (fun i ↦ -partialDeriv i (geomScalarPotentialBloch coeff B) R) := by rfl

@[simp]
theorem geomElectricField_apply {d : ℕ} (coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    geomElectricField coeff B R i = -partialDeriv i (geomScalarPotentialBloch coeff B) R := by rfl

private lemma contDiffAt_unitVec {d : ℕ} {n : WithTop ℕ∞}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {R : EuclideanSpace ℝ (Fin d)}
    (hB : ContDiffAt ℝ n B R) (hBx : B R ≠ 0) :
    ContDiffAt ℝ n (fun x ↦ unitVec (B x)) R := by
  have hnorm_cd : ContDiffAt ℝ n (fun x ↦ ‖B x‖) R := hB.norm ℝ hBx
  have hnorm_ne : ‖B R‖ ≠ 0 := norm_ne_zero_iff.mpr hBx
  have hinv_cd : ContDiffAt ℝ n (fun x ↦ ‖B x‖⁻¹) R := hnorm_cd.inv hnorm_ne
  have heq : (fun x ↦ unitVec (B x)) = fun x ↦ ‖B x‖⁻¹ • B x := funext fun x ↦ unitVec_def (B x)
  rw [heq]; exact hinv_cd.smul hB

private lemma contDiffAt_geomScalarPotentialBloch {d : ℕ} (coeff : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {R : EuclideanSpace ℝ (Fin d)}
    (hB : ContDiffAt ℝ 3 B R) (hBx : B R ≠ 0) :
    ContDiffAt ℝ 2 (geomScalarPotentialBloch coeff B) R := by
  have hu : ContDiffAt ℝ 3 (fun x ↦ unitVec (B x)) R := contDiffAt_unitVec hB hBx
  have hpd : ∀ i : Fin d, ContDiffAt ℝ 2 (partialDeriv i (fun x ↦ unitVec (B x))) R := fun i ↦ by
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ (fun x ↦ unitVec (B x))) R :=
      hu.fderiv_right (m := 2) (by norm_num)
    have hfun : partialDeriv i (fun x ↦ unitVec (B x)) =
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.basisFun (Fin d) ℝ i)) ∘ fderiv ℝ (fun x ↦ unitVec (B x)) :=
      funext fun x ↦ partialDeriv_def i _ x
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.basisFun (Fin d) ℝ i)).contDiff.contDiffAt.comp R hfd
  have hsum : ContDiffAt ℝ 2
      (fun x ↦ ∑ i : Fin d, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2) R :=
    ContDiffAt.sum fun i _ ↦ (hpd i).norm_sq ℝ
  have hfun : geomScalarPotentialBloch coeff B =
      fun x ↦ (coeff / 4) * ∑ i : Fin d, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 :=
    funext fun x ↦ geomScalarPotentialBloch_def coeff B x
  rw [hfun]; exact contDiffAt_const.mul hsum

/-- **Section 7 curl-freeness of `E_geom` (`mainclean.tex:534`)**:
In any region where `B` is `C³` and nonvanishing (`B R ≠ 0`), the geometric electric field
`E_geom = -∇V_geom` is curl-free: `∂ᵢ (E_geom)ⱼ - ∂ⱼ (E_geom)ᵢ = 0`. -/
theorem geomElectricField_curl_zero {d : ℕ} (coeff : ℝ)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {R : EuclideanSpace ℝ (Fin d)}
    (hB : ContDiffAt ℝ 3 B R) (hBx : B R ≠ 0) (i j : Fin d) :
    partialDeriv i (fun x ↦ geomElectricField coeff B x j) R -
      partialDeriv j (fun x ↦ geomElectricField coeff B x i) R = 0 := by
  have hV : ContDiffAt ℝ 2 (geomScalarPotentialBloch coeff B) R :=
    contDiffAt_geomScalarPotentialBloch coeff hB hBx
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hV with ⟨V', ⟨u, hu, hVu⟩, hV'⟩
  have hV'' : HasFDerivAt V' (fderiv ℝ V' R) R :=
    (hV'.differentiableAt one_ne_zero).hasFDerivAt
  have hder (k : Fin d) : HasFDerivAt (fun x ↦ geomElectricField coeff B x k)
      (-((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ k)).comp
        (fderiv ℝ V' R))) R := by
    have hpos : HasFDerivAt (partialDeriv k (geomScalarPotentialBloch coeff B))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ k)).comp
          (fderiv ℝ V' R)) R :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ k)).hasFDerivAt.comp
        R hV'').congr_of_eventuallyEq (Filter.eventually_of_mem hu fun x hx ↦ by
          rw [partialDeriv_def, (hVu x hx).fderiv]; rfl)
    have hfun : (fun x ↦ geomElectricField coeff B x k) =
        fun x ↦ -partialDeriv k (geomScalarPotentialBloch coeff B) x :=
      funext fun x ↦ geomElectricField_apply coeff B x k
    rw [hfun]; exact hpos.fun_neg
  have hsymm := second_derivative_symmetric_of_eventually_of_real
    (Filter.eventually_of_mem hu hVu) hV''
    (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)
  rw [partialDeriv_def, (hder j).fderiv, partialDeriv_def, (hder i).fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sub_neg_eq_add]
  linarith [hsymm]

/-- **Section 7 non-divergence-free witness (`mainclean.tex:534-537`)**:
For the static source-free Maxwell quadrupole field `B(x, y, z) = (x, -y, 1)`, `B` is smooth,
harmonic, divergence-free (`∇·B = 0`), curl-free (`∇×B = 0`), and nonvanishing everywhere,
`E_geom` is curl-free, and `V_geom(x, y, z) = (coeff / 4) (2 + x² + y²) / (1 + x² + y²)²`, so at
the origin `div E_geom(0) = 3 * coeff ≠ 0` whenever `coeff ≠ 0`. -/
theorem geomElectricField_non_divFree_witness {coeff : ℝ} (hcoeff : coeff ≠ 0) :
    let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ !₂[x 0, -x 1, 1]
    ContDiff ℝ (⊤ : ℕ∞) B ∧ HarmonicAt B 0 ∧
    (∑ i : Fin 3, partialDeriv i B 0 i = 0) ∧
    (∀ i j : Fin 3, partialDeriv i B 0 j - partialDeriv j B 0 i = 0) ∧
    B 0 ≠ 0 ∧
    (∀ i j : Fin 3,
      partialDeriv i (fun x ↦ geomElectricField coeff B x j) 0 -
        partialDeriv j (fun x ↦ geomElectricField coeff B x i) 0 = 0) ∧
    (∑ i : Fin 3, partialDeriv i (fun x ↦ geomElectricField coeff B x i) 0 = 3 * coeff) ∧
    (∑ i : Fin 3, partialDeriv i (fun x ↦ geomElectricField coeff B x i) 0 ≠ 0) := by
  intro B
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
        | 1 => -EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
        | 2 => 0)
  have hBL : B = fun y ↦ L y + !₂[0, 0, 1] := by
    ext y k; fin_cases k <;> simp [B, L]
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) B := by
    rw [hBL]; exact L.contDiff.add contDiff_const
  have hB_harm : HarmonicAt B 0 := by
    have hid : AnalyticAt ℂ id (e2ToComplex (proj01CLM (0 : EuclideanSpace ℝ (Fin 3)))) :=
      analyticAt_id
    have h2 : HarmonicAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ !₂[q 0, -q 1])
        (proj01CLM (0 : EuclideanSpace ℝ (Fin 3))) := by
      simpa [e2ToComplex_apply] using harmonicAt_conj_of_analyticAt hid
    have h3 : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        lift2To3CLM !₂[(proj01CLM y) 0, -(proj01CLM y) 1]) 0 :=
      (harmonicAt_comp_proj01 h2).comp_CLM lift2To3CLM
    have h4 : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        lift2To3CLM !₂[(proj01CLM y) 0, -(proj01CLM y) 1] + !₂[0, 0, 1]) 0 :=
      h3.add (harmonicAt_const (!₂[(0 : ℝ), 0, 1]))
    have hEq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        lift2To3CLM !₂[(proj01CLM y) 0, -(proj01CLM y) 1] + !₂[0, 0, 1]) = B := by
      ext y k; fin_cases k <;> simp [B]
    exact hEq ▸ h4
  have hB_ne : ∀ x : EuclideanSpace ℝ (Fin 3), B x ≠ 0 := fun x hx ↦ by
    have h2 := congrFun (congrArg WithLp.ofLp hx) 2; simp [B] at h2
  have hcurl := fun i j ↦
    geomElectricField_curl_zero coeff ((hB_cd.contDiffAt (x := 0)).of_le (by norm_num))
      (hB_ne 0) i j
  have hpd_B0 (x : EuclideanSpace ℝ (Fin 3)) : partialDeriv 0 B x = !₂[1, 0, 0] := by
    rw [hBL, partialDeriv_def, (L.hasFDerivAt.add_const _).fderiv]
    ext k; fin_cases k <;> simp [L, EuclideanSpace.basisFun_apply]
  have hpd_B1 (x : EuclideanSpace ℝ (Fin 3)) : partialDeriv 1 B x = !₂[0, -1, 0] := by
    rw [hBL, partialDeriv_def, (L.hasFDerivAt.add_const _).fderiv]
    ext k; fin_cases k <;> simp [L, EuclideanSpace.basisFun_apply]
  have hpd_B2 (x : EuclideanSpace ℝ (Fin 3)) : partialDeriv 2 B x = 0 := by
    rw [hBL, partialDeriv_def, (L.hasFDerivAt.add_const _).fderiv]
    ext k; fin_cases k <;> simp [L, EuclideanSpace.basisFun_apply]
  have hB_div : ∑ i : Fin 3, partialDeriv i B 0 i = 0 := by
    rw [Fin.sum_univ_three, hpd_B0 0, hpd_B1 0, hpd_B2 0]
    simp
  have hB_curl : ∀ i j : Fin 3, partialDeriv i B 0 j - partialDeriv j B 0 i = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hpd_B0 0, hpd_B1 0, hpd_B2 0]
  have hV_closed : ∀ x : EuclideanSpace ℝ (Fin 3), geomScalarPotentialBloch coeff B x =
      (coeff / 4) * ((2 + x 0 ^ 2 + x 1 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2) := fun x ↦ by
    rw [geomScalarPotentialBloch_def]
    have hd := (hB_cd.contDiffAt (x := x)).differentiableAt (by simp)
    have hnsq : ‖B x‖ ^ 2 = 1 + x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [B]; ring
    have ht0 : ‖partialDeriv 0 (fun y ↦ unitVec (B y)) x‖ ^ 2 =
        (1 + x 1 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
      rw [norm_sq_partialDeriv_unitVec hd (hB_ne x) 0, hpd_B0 x]
      have hn1 : ‖!₂[(1 : ℝ), 0, 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
      have hin : ⟪B x, !₂[(1 : ℝ), 0, 0]⟫_ℝ = x 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [B]
      rw [hn1, hin, hnsq, show ‖B x‖ ^ 4 = (‖B x‖ ^ 2) ^ 2 by ring, hnsq]
      ring
    have ht1 : ‖partialDeriv 1 (fun y ↦ unitVec (B y)) x‖ ^ 2 =
        (1 + x 0 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
      rw [norm_sq_partialDeriv_unitVec hd (hB_ne x) 1, hpd_B1 x]
      have hn1 : ‖!₂[(0 : ℝ), -1, 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
      have hin : ⟪B x, !₂[(0 : ℝ), -1, 0]⟫_ℝ = x 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [B]
      rw [hn1, hin, hnsq, show ‖B x‖ ^ 4 = (‖B x‖ ^ 2) ^ 2 by ring, hnsq]
      ring
    have ht2 : ‖partialDeriv 2 (fun y ↦ unitVec (B y)) x‖ ^ 2 = 0 := by
      rw [norm_sq_partialDeriv_unitVec hd (hB_ne x) 2, hpd_B2 x]; simp
    rw [Fin.sum_univ_three, ht0, ht1, ht2, add_zero]
    ring
  have hE_closed (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
      geomElectricField coeff B x k =
        if k = 0 then (coeff / 2) * (x 0 * (3 + x 0 ^ 2 + x 1 ^ 2) /
          (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)
        else if k = 1 then (coeff / 2) * (x 1 * (3 + x 0 ^ 2 + x 1 ^ 2) /
          (1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)
        else 0 := by
    have hfun : geomScalarPotentialBloch coeff B =
        fun y ↦ (coeff / 4) * ((2 + y 0 ^ 2 + y 1 ^ 2) * ((1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹) := by
      ext y; rw [hV_closed y, div_eq_mul_inv (2 + y 0 ^ 2 + y 1 ^ 2)]
    have hpx (j : Fin 3) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hd_num : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 + y 0 ^ 2 + y 1 ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
          (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
          ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
        simpa [pow_one, mul_comm] using (hpx 0).pow 2
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2)
          ((2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
        simpa [pow_one, mul_comm] using (hpx 1).pow 2
      simpa using ((hasFDerivAt_const (2 : ℝ) x).fun_add h0).fun_add h1
    have hd_den_base : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + y 0 ^ 2 + y 1 ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
          (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
          ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
        simpa [pow_one, mul_comm] using (hpx 0).pow 2
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2)
          ((2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
        simpa [pow_one, mul_comm] using (hpx 1).pow 2
      simpa using ((hasFDerivAt_const (1 : ℝ) x).fun_add h0).fun_add h1
    set s := 1 + x 0 ^ 2 + x 1 ^ 2
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hpj (j k' : Fin 3) :
        (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.basisFun (Fin 3) ℝ k') =
          if j = k' then 1 else 0 := by
      change PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) j (EuclideanSpace.basisFun (Fin 3) ℝ k') = _
      fin_cases j <;> fin_cases k' <;> simp [PiLp.proj_apply, EuclideanSpace.basisFun_apply]
    have hd_den_sq := hd_den_base.pow 2
    have hd_inv : HasFDerivAt (fun y ↦ ((1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹)
        (((-2 : ℝ) / s ^ 3) •
          ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) x := by
      have hcomp := (hasDerivAt_inv (pow_ne_zero 2 hs_pos.ne')).comp_hasFDerivAt x hd_den_sq
      have hfn : (Inv.inv ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2) =
          fun y ↦ ((1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹ := rfl
      have hsc : (-((s ^ 2) ^ 2)⁻¹) • ((2 • s ^ (2 - 1)) •
            ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
              (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) =
          ((-2 : ℝ) / s ^ 3) • ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) := by
        rw [smul_smul]; congr 1
        simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
        field_simp [hs_pos.ne']
      exact hfn ▸ hsc ▸ hcomp
    have hd_prod := (hd_num.fun_mul hd_inv).const_mul (coeff / 4)
    have h1s : 1 + x 0 ^ 2 + x 1 ^ 2 = s := rfl
    have h2s : 2 + x 0 ^ 2 + x 1 ^ 2 = 1 + s := by dsimp only [s]; ring
    have h3s : 3 + x 0 ^ 2 + x 1 ^ 2 = 2 + s := by dsimp only [s]; ring
    rw [geomElectricField_apply, partialDeriv_def, hfun, hd_prod.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, hpj, h1s, h2s, h3s]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
    · simp only [Fin.reduceEq, ↓reduceIte]
      field_simp [hs_pos.ne']; ring
    · simp only [Fin.reduceEq, ↓reduceIte]
      field_simp [hs_pos.ne']; ring
    · simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, neg_zero]
  have hdiv_term (k : Fin 3) :
      partialDeriv k (fun x ↦ geomElectricField coeff B x k) 0 =
        if k = 2 then 0 else (3 / 2 : ℝ) * coeff := by
    have hfun : (fun x ↦ geomElectricField coeff B x k) = fun x ↦
        if k = 0 then (coeff / 2) * (x 0 * (3 + x 0 ^ 2 + x 1 ^ 2) *
          ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)⁻¹)
        else if k = 1 then (coeff / 2) * (x 1 * (3 + x 0 ^ 2 + x 1 ^ 2) *
          ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)⁻¹)
        else 0 := funext fun x ↦ by
      rw [hE_closed x k]; split_ifs <;> simp [div_eq_mul_inv]
    rw [partialDeriv_def, hfun]
    have hpx (j : Fin 3) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℝ))
        (EuclideanSpace.proj (𝕜 := ℝ) j) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hd_num (j : Fin 3) :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j * ((3 : ℝ) + y 0 ^ 2 + y 1 ^ 2))
          ((3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) 0 := by
      have hd_poly :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (3 : ℝ) + y 0 ^ 2 + y 1 ^ 2)
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
        have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 : ℝ) ^ 2)
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
          simpa using (hpx 0).pow 2
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1 : ℝ) ^ 2)
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
          simpa using (hpx 1).pow 2
        simpa using ((hasFDerivAt_const (3 : ℝ) 0).fun_add h0).fun_add h1
      have hmul := (hpx j).fun_mul hd_poly
      have heq :
          ((0 : EuclideanSpace ℝ (Fin 3)) j • (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
            ((3 : ℝ) + (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) j) =
          (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j := by
        ext v; simp
      exact heq ▸ hmul
    have hd_inv : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((1 + y 0 ^ 2 + y 1 ^ 2) ^ 3)⁻¹)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 : ℝ) ^ 2)
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
        simpa using (hpx 0).pow 2
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1 : ℝ) ^ 2)
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
        simpa using (hpx 1).pow 2
      have hden :
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + y 0 ^ 2 + y 1 ^ 2)
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
        simpa using ((hasFDerivAt_const (1 : ℝ) 0).fun_add h0).fun_add h1
      have hden3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + y 0 ^ 2 + y 1 ^ 2) ^ 3)
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by simpa using hden.pow 3
      have hval : (1 + ((0 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
          ((0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) ^ 3 = 1 := by simp
      have hcomp := (hasDerivAt_inv (by rw [hval]; exact one_ne_zero)).comp_hasFDerivAt 0 hden3
      rw [smul_zero] at hcomp; exact hcomp
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
    · simp only [Fin.reduceEq, ↓reduceIte]
      have hd : HasFDerivAt (fun x ↦ (coeff / 2) * (x 0 * (3 + x 0 ^ 2 + x 1 ^ 2) *
            ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)⁻¹))
          (((3 / 2 : ℝ) * coeff) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) 0 := by
        have h := ((hd_num 0).fun_mul hd_inv).const_mul (coeff / 2)
        have heq : (coeff / 2) •
            (((0 : EuclideanSpace ℝ (Fin 3)) 0 * ((3 : ℝ) +
              (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)) •
              (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
            ((1 + (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ^ 3)⁻¹ •
              ((3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) =
            ((3 / 2 : ℝ) * coeff) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := by
          ext v; simp; ring
        exact heq ▸ h
      rw [hd.fderiv]; simp
    · simp only [Fin.reduceEq, ↓reduceIte]
      have hd : HasFDerivAt (fun x ↦ (coeff / 2) * (x 1 * (3 + x 0 ^ 2 + x 1 ^ 2) *
            ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 3)⁻¹))
          (((3 / 2 : ℝ) * coeff) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) 0 := by
        have h := ((hd_num 1).fun_mul hd_inv).const_mul (coeff / 2)
        have heq : (coeff / 2) •
            (((0 : EuclideanSpace ℝ (Fin 3)) 1 * ((3 : ℝ) +
              (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)) •
              (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
            ((1 + (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) ^ 3)⁻¹ •
              ((3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) =
            ((3 / 2 : ℝ) * coeff) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) := by
          ext v; simp; ring
        exact heq ▸ h
      rw [hd.fderiv]; simp
    · simp
  have hdiv : ∑ i : Fin 3, partialDeriv i (fun x ↦ geomElectricField coeff B x i) 0 =
      3 * coeff := by
    rw [Fin.sum_univ_three, hdiv_term 0, hdiv_term 1, hdiv_term 2]
    simp; ring
  refine ⟨hB_cd, hB_harm, hB_div, hB_curl, hB_ne 0, hcurl, hdiv, ?_⟩
  rw [hdiv]; exact mul_ne_zero (by norm_num) hcoeff

end GeometricElectricField

/-! ### 3. Single-Wire Holomorphic Biot-Savart Identities -/

section SingleWire

/-- Complex Biot-Savart identity for a single infinite straight wire at `(x₀, y₀)` with current
`I`: away from the wire (`p ≠ !₂[x₀, y₀]`),
`b₀ - i b₁ = i * I / ((x₀ + i y₀) - (p 0 + i p 1))`. -/
theorem singleWireField_complex_eq (x₀ y₀ I : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ !₂[x₀, y₀]) :
    (singleWireField x₀ y₀ I p 0 : ℂ) - Complex.I * (singleWireField x₀ y₀ I p 1 : ℂ) =
      Complex.I * (I : ℂ) / (((x₀ : ℂ) + Complex.I * (y₀ : ℂ)) - e2ToComplex p) := by
  have hne_sq : (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 ≠ 0 := by
    intro h0
    apply hp
    have hdx : p 0 - x₀ = 0 := by nlinarith [sq_nonneg (p 0 - x₀), sq_nonneg (p 1 - y₀)]
    have hdy : p 1 - y₀ = 0 := by nlinarith [sq_nonneg (p 0 - x₀), sq_nonneg (p 1 - y₀)]
    ext k; fin_cases k <;> simp <;> linarith
  have hden_ne : ((x₀ : ℂ) + Complex.I * (y₀ : ℂ)) - ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, one_mul, add_zero, zero_add,
      Complex.zero_re, Complex.zero_im] at hre him
    apply hne_sq
    rw [show p 0 - x₀ = -(x₀ - p 0) by ring, show p 1 - y₀ = -(y₀ - p 1) by ring, hre, him]
    norm_num
  have hne_c : ((p 0 : ℂ) - (x₀ : ℂ)) ^ 2 + ((p 1 : ℂ) - (y₀ : ℂ)) ^ 2 ≠ 0 := by
    exact_mod_cast hne_sq
  simp only [singleWireField_apply_zero, singleWireField_apply_one, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_neg, e2ToComplex_apply]
  have hlhs :
      ((I : ℂ) / (((p 0 : ℂ) - x₀) ^ 2 + ((p 1 : ℂ) - y₀) ^ 2)) * -((p 1 : ℂ) - y₀) -
        Complex.I * (((I : ℂ) / (((p 0 : ℂ) - x₀) ^ 2 + ((p 1 : ℂ) - y₀) ^ 2)) *
          ((p 0 : ℂ) - x₀)) =
      ((I : ℂ) * (-((p 1 : ℂ) - y₀) - Complex.I * ((p 0 : ℂ) - x₀))) /
        (((p 0 : ℂ) - x₀) ^ 2 + ((p 1 : ℂ) - y₀) ^ 2) := by ring
  rw [hlhs, div_eq_div_iff hne_c hden_ne]
  linear_combination (I : ℂ) * ((p 0 : ℂ) - x₀) * ((p 1 : ℂ) - y₀) * Complex.I_sq

/-- A single straight wire field is harmonic at every point away from the wire. -/
theorem singleWireField_harmonicAt (x₀ y₀ I : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ !₂[x₀, y₀]) : HarmonicAt (singleWireField x₀ y₀ I) p := by
  let w : ℂ := (x₀ : ℂ) + Complex.I * (y₀ : ℂ)
  let f : ℂ → ℂ := fun z ↦ Complex.I * (I : ℂ) / (w - z)
  have hzw : w - e2ToComplex p ≠ 0 := by
    intro h0; apply hp
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [w, e2ToComplex_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, one_mul, add_zero, zero_add,
      Complex.zero_re, Complex.zero_im] at hre him
    ext k; fin_cases k <;> simp <;> linarith
  have han : AnalyticAt ℂ f (e2ToComplex p) :=
    analyticAt_const.div (analyticAt_const.sub analyticAt_id) hzw
  have hharm := harmonicAt_conj_of_analyticAt han
  have hev_ne : ∀ᶠ q in 𝓝 p, q ≠ !₂[x₀, y₀] := continuousAt_id.eventually_ne hp
  have heq : singleWireField x₀ y₀ I =ᶠ[𝓝 p]
      fun q ↦ !₂[(f (e2ToComplex q)).re, -(f (e2ToComplex q)).im] := by
    filter_upwards [hev_ne] with q hq
    have hcomp : (singleWireField x₀ y₀ I q 0 : ℂ) -
        Complex.I * (singleWireField x₀ y₀ I q 1 : ℂ) = f (e2ToComplex q) :=
      singleWireField_complex_eq x₀ y₀ I hq
    ext k; fin_cases k
    · have hre := congrArg Complex.re hcomp
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero] at hre
      change singleWireField x₀ y₀ I q 0 = (f (e2ToComplex q)).re
      exact hre
    · have him := congrArg Complex.im hcomp
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, zero_add, zero_sub] at him
      change singleWireField x₀ y₀ I q 1 = -(f (e2ToComplex q)).im
      linarith [him]
  exact (harmonicAt_congr_nhds heq).2 hharm

/-- A single straight wire field is divergence-free away from the wire. -/
theorem singleWireField_div_zero (x₀ y₀ I : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ !₂[x₀, y₀]) :
    partialDeriv 0 (singleWireField x₀ y₀ I) p 0 +
      partialDeriv 1 (singleWireField x₀ y₀ I) p 1 = 0 := by
  let w : ℂ := (x₀ : ℂ) + Complex.I * (y₀ : ℂ)
  let f : ℂ → ℂ := fun z ↦ Complex.I * (I : ℂ) / (w - z)
  have hzw : w - e2ToComplex p ≠ 0 := by
    intro h0; apply hp
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [w, e2ToComplex_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, one_mul, add_zero, zero_add,
      Complex.zero_re, Complex.zero_im] at hre him
    ext k; fin_cases k <;> simp <;> linarith
  have hder : HasDerivAt f (Complex.I * (I : ℂ) / (w - e2ToComplex p) ^ 2) (e2ToComplex p) := by
    have hden : HasDerivAt (fun z ↦ w - z) (-1) (e2ToComplex p) := by
      simpa using (hasDerivAt_const (e2ToComplex p) w).fun_sub (hasDerivAt_id (e2ToComplex p))
    have hdiv := (hasDerivAt_const (e2ToComplex p) (Complex.I * (I : ℂ))).div hden hzw
    refine hdiv.congr_deriv ?_; ring
  have hev_ne : ∀ᶠ q in 𝓝 p, q ≠ !₂[x₀, y₀] := continuousAt_id.eventually_ne hp
  have heq : singleWireField x₀ y₀ I =ᶠ[𝓝 p]
      fun q ↦ !₂[(f (e2ToComplex q)).re, -(f (e2ToComplex q)).im] := by
    filter_upwards [hev_ne] with q hq
    have hcomp : (singleWireField x₀ y₀ I q 0 : ℂ) -
        Complex.I * (singleWireField x₀ y₀ I q 1 : ℂ) = f (e2ToComplex q) :=
      singleWireField_complex_eq x₀ y₀ I hq
    ext k; fin_cases k
    · have hre := congrArg Complex.re hcomp
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero] at hre
      change singleWireField x₀ y₀ I q 0 = (f (e2ToComplex q)).re
      exact hre
    · have him := congrArg Complex.im hcomp
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, zero_add, zero_sub] at him
      change singleWireField x₀ y₀ I q 1 = -(f (e2ToComplex q)).im
      linarith [him]
  exact (cauchyRiemann_partialDerivs hder heq).2.2

end SingleWire

end Papers.arxiv_2208_03001
