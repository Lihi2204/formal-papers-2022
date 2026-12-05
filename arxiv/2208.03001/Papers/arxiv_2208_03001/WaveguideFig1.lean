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
public import Papers.arxiv_2208_03001.GeomElectricField
public import Papers.arxiv_2208_03001.Waveguide
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic

/-!
# `N`-Wire Waveguide Discrete Symmetry and Figure 1 (`N = 10`) Barrier Analysis (Section 7)

Formalization of the discrete `2π / N` rotational symmetry of the `N`-wire geometric atom waveguide
and the complete Figure 1 (`N = 10`) confining-barrier and radial-falloff analysis
(`mainclean.tex:562-576`, `geomwaveguide.pdf`) of Joseph Samuel, *Born-Oppenheimer and the
Geometry of Ray Space: an application to cold atoms* (`arXiv:2208.03001v1`).

## Main declarations

* `Papers.arxiv_2208_03001.zAxisRotation`, `waveguide_rotational_symmetry`: discrete `2πk / N`
  rotational equivariance of `waveguideField N a I B₀` and exact invariance of `V_dyn`, `V_geom`,
  and `V = V_dyn + V_geom` away from the wires.
* `Papers.arxiv_2208_03001.waveguide_fig1_n10`: Figure 1 (`N = 10, a = 1, I = 1, B₀ = 1,
  coeff = 1, μ = 1/20`) proof showing axial minimum `-1/20`, strict 2D transverse minimum,
  positive barrier `V > 0` across the entire circle `r = 3/4`, asymptotic falloff `V < 0` for
  `r ≥ 8`, and `V(x) → -1/20` as `r → ∞`.

## Source correspondence

Corresponds to Section 7 (`mainclean.tex:565-576` and Figure 1 `geomwaveguide.pdf`) of
`arXiv:2208.03001v1`.

## Formalization Notes

None in the waveguide rotational symmetry or Figure 1 profile.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace
open scoped Topology

/-- Linear isometry equivalence rotating the `(x 0, x 1)` plane by angle `θ` while fixing `x 2`. -/
noncomputable def zAxisRotation (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  invFun x := !₂[Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  map_add' x y := by
    ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by
    ext k; fin_cases k <;> simp <;> ring
  left_inv x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    ext k; fin_cases k
    · change Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
          Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
      linear_combination x 0 * hcs
    · change -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
          Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
      linear_combination x 1 * hcs
    · rfl
  right_inv x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    ext k; fin_cases k
    · change Real.cos θ * (Real.cos θ * x 0 + Real.sin θ * x 1) -
          Real.sin θ * (-Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
      linear_combination x 0 * hcs
    · change Real.sin θ * (Real.cos θ * x 0 + Real.sin θ * x 1) +
          Real.cos θ * (-Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
      linear_combination x 1 * hcs
    · rfl
  norm_map' x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have h1 : ‖!₂[Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1, x 2]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
      change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
          (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
    calc ‖!₂[Real.cos θ * x 0 - Real.sin θ * x 1,
          Real.sin θ * x 0 + Real.cos θ * x 1, x 2]‖
        = Real.sqrt (‖!₂[Real.cos θ * x 0 - Real.sin θ * x 1,
            Real.sin θ * x 0 + Real.cos θ * x 1, x 2]‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖x‖ ^ 2) := by rw [h1]
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)

theorem zAxisRotation_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ x =
      !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := by rfl

@[simp]
theorem zAxisRotation_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

@[simp]
theorem zAxisRotation_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

@[simp]
theorem zAxisRotation_apply_two (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ x 2 = x 2 := by rfl

private lemma sum_norm_sq_fderiv_comp_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {u : E → F} {x : E} (R : E ≃ₗᵢ[ℝ] E) (hu : DifferentiableAt ℝ u (R x))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {κ : Type*} [Fintype κ] (c : OrthonormalBasis κ ℝ F) :
    ∑ i : ι, ‖fderiv ℝ (u ∘ R) x (b i)‖ ^ 2 = ∑ i : ι, ‖fderiv ℝ u (R x) (b i)‖ ^ 2 := by
  let b' : OrthonormalBasis ι ℝ E := b.map R
  have hfd : fderiv ℝ (u ∘ R) x = (fderiv ℝ u (R x)).comp R.toContinuousLinearMap :=
    (hu.hasFDerivAt.comp x R.toContinuousLinearMap.hasFDerivAt).fderiv
  have h1 : ∀ i : ι, fderiv ℝ (u ∘ R) x (b i) = fderiv ℝ u (R x) (b' i) := fun i ↦ by
    rw [hfd]; rfl
  simp_rw [h1]
  let T := fderiv ℝ u (R x)
  have hexp (v : OrthonormalBasis ι ℝ E) :
      ∑ i : ι, ‖T (v i)‖ ^ 2 = ∑ j : κ, ‖T.adjoint (c j)‖ ^ 2 := by
    have hnorm (w : F) : ‖w‖ ^ 2 = ∑ j : κ, ⟪c j, w⟫_ℝ ^ 2 := by
      rw [← c.sum_sq_inner_right w]
    simp_rw [hnorm (T (v _))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj (i : ι) : ⟪c j, T (v i)⟫_ℝ = ⟪T.adjoint (c j), v i⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left T (v i) (c j)).symm
    simp_rw [hadj]
    exact v.sum_sq_inner_left (T.adjoint (c j))
  rw [hexp b', hexp b]

/-- **Section 7 Waveguide `2π k / N` Discrete Rotational Symmetry (`mainclean.tex:565-572`)**:
Rotating by `θ = 2π k / N` around the `z`-axis is an equivariance of `waveguideField N a I B₀`
away from the wires (`z ^ N ≠ a ^ N`) and leaves `V_dyn`, `V_geom`, and the total potential
`V = V_dyn + V_geom` invariant (`B₀ ≠ 0`). -/
theorem waveguide_rotational_symmetry {N : ℕ} (hN : 1 ≤ N) (a I : ℝ)
    {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (μ coeff : ℝ) (k : ℤ) {x : EuclideanSpace ℝ (Fin 3)}
    (hz : (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N) :
    let θ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    let R := zAxisRotation θ
    let B := waveguideField N a I B₀
    B (R x) = R (B x) ∧
    dynPotential μ B (R x) = dynPotential μ B x ∧
    geomScalarPotentialBloch coeff B (R x) = geomScalarPotentialBloch coeff B x := by
  intro θ R B
  set ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hω_pow : ω ^ N = 1 := by
    dsimp only [ω, θ]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Complex.exp_nat_mul]
    have heq : (N : ℂ) * (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        (k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hN_ne]
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hω_inv : ω⁻¹ = star ω := by
    have h := Complex.mul_conj ω
    rw [Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one] at h
    exact inv_eq_of_mul_eq_one_right h
  have hcos : ω = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    dsimp only [ω]; rw [mul_comm, Complex.exp_ofReal_mul_I]; ring
  have hstar : star ω = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [hcos]; apply Complex.ext <;> simp
  have hzr_fn (y : EuclideanSpace ℝ (Fin 3)) :
      e2ToComplex !₂[(R y) 0, (R y) 1] = ω * e2ToComplex !₂[y 0, y 1] := by
    have h0 : (!₂[(R y) 0, (R y) 1] : EuclideanSpace ℝ (Fin 2)) 0 =
        Real.cos θ * y 0 - Real.sin θ * y 1 := rfl
    have h1 : (!₂[(R y) 0, (R y) 1] : EuclideanSpace ℝ (Fin 2)) 1 =
        Real.sin θ * y 0 + Real.cos θ * y 1 := rfl
    have hy0 : (!₂[y 0, y 1] : EuclideanSpace ℝ (Fin 2)) 0 = y 0 := rfl
    have hy1 : (!₂[y 0, y 1] : EuclideanSpace ℝ (Fin 2)) 1 = y 1 := rfl
    rw [e2ToComplex_apply, e2ToComplex_apply, h0, h1, hy0, hy1, hcos]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(y 1 : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq
  have hz_rot_pow : (e2ToComplex !₂[(R x) 0, (R x) 1]) ^ N ≠ (a : ℂ) ^ N := by
    rw [hzr_fn x, mul_pow, hω_pow, one_mul]; exact hz
  have hholo_rot (y : EuclideanSpace ℝ (Fin 3)) :
      waveguideHolo N a I (ω * e2ToComplex !₂[y 0, y 1]) =
        star ω * waveguideHolo N a I (e2ToComplex !₂[y 0, y 1]) := by
    rw [waveguideHolo_def, waveguideHolo_def]
    simp_rw [mul_pow]
    rw [hω_pow, one_mul]
    have hpow : ω ^ (N - 1) = ω⁻¹ := by
      have h1 : ω ^ (N - 1) * ω = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hN, hω_pow]
      exact eq_inv_of_mul_eq_one_left h1
    rw [hpow, hω_inv]; ring
  have hB_equiv : ∀ y : EuclideanSpace ℝ (Fin 3),
      (e2ToComplex !₂[y 0, y 1]) ^ N ≠ (a : ℂ) ^ N → B (R y) = R (B y) := fun y hy ↦ by
    have hyR : (e2ToComplex !₂[(R y) 0, (R y) 1]) ^ N ≠ (a : ℂ) ^ N := by
      rw [hzr_fn y, mul_pow, hω_pow, one_mul]; exact hy
    have hc1 := waveguideField_complex_eq hN a I B₀ hy
    have hc2 := waveguideField_complex_eq hN a I B₀ hyR
    rw [hzr_fn y, hholo_rot y, ← hc1, hstar] at hc2
    ext j; fin_cases j
    · have hre := congrArg Complex.re hc2
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im] at hre
      change B (R y) 0 = Real.cos θ * B y 0 - Real.sin θ * B y 1
      linarith [hre]
    · have him := congrArg Complex.im hc2
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.sub_re, Complex.mul_re] at him
      change B (R y) 1 = Real.sin θ * B y 0 + Real.cos θ * B y 1
      linarith [him]
    · simp [R, B, waveguideField_def]
  have hequiv := hB_equiv x hz
  refine ⟨hequiv, ?_, ?_⟩
  · rw [dynPotential_def, dynPotential_def, hequiv, R.norm_map]
  · let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ unitVec (B y)
    have hunit_eq : (fun y ↦ u (R y)) =ᶠ[𝓝 x] fun y ↦ R (u y) := by
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
          (e2ToComplex !₂[y 0, y 1]) ^ N := by
        have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (e2ToComplex !₂[y 0, y 1]) ^ N) =
            fun y ↦ (e2ToComplex (proj01CLM y)) ^ N := funext fun y ↦ by simp [proj01CLM_apply]
        rw [hfn]
        exact (e2ToComplex.continuous.comp proj01CLM.continuous).pow N
      filter_upwards [hcont.continuousAt.eventually_ne hz] with y hy
      dsimp only [u]; rw [hB_equiv y hy, unitVec_def, unitVec_def, R.norm_map, R.map_smul]
    have hB_cd_Rx : ContDiffAt ℝ 2 B (R x) :=
      (waveguideField_harmonicAt hN a I B₀ hz_rot_pow).1.1
    have hB_cd_x : ContDiffAt ℝ 2 B x :=
      (waveguideField_harmonicAt hN a I B₀ hz).1.1
    have hBRx_ne : B (R x) ≠ 0 := fun h0 ↦ by
      have h2 := congrFun (congrArg WithLp.ofLp h0) 2
      exact hB₀ (by simpa [B, waveguideField_def] using h2)
    have hBx_ne : B x ≠ 0 := fun h0 ↦ by
      have h2 := congrFun (congrArg WithLp.ofLp h0) 2
      exact hB₀ (by simpa [B, waveguideField_def] using h2)
    have hu_diff_Rx : DifferentiableAt ℝ u (R x) := by
      have hfn : u = fun y ↦ ‖B y‖⁻¹ • B y := funext fun y ↦ unitVec_def (B y)
      rw [hfn]
      exact (((hB_cd_Rx.norm ℝ hBRx_ne).inv (norm_ne_zero_iff.mpr hBRx_ne)).smul
        hB_cd_Rx).differentiableAt two_ne_zero
    have hu_diff_x : DifferentiableAt ℝ u x := by
      have hfn : u = fun y ↦ ‖B y‖⁻¹ • B y := funext fun y ↦ unitVec_def (B y)
      rw [hfn]
      exact (((hB_cd_x.norm ℝ hBx_ne).inv (norm_ne_zero_iff.mpr hBx_ne)).smul
        hB_cd_x).differentiableAt two_ne_zero
    have hsum1 := sum_norm_sq_fderiv_comp_linearIsometry R hu_diff_Rx
      (EuclideanSpace.basisFun (Fin 3) ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ)
    have hfd_comp : fderiv ℝ (u ∘ R) x = R.toContinuousLinearMap.comp (fderiv ℝ u x) := by
      have hev' : (u ∘ R) =ᶠ[𝓝 x] (R.toContinuousLinearMap ∘ u) := hunit_eq
      rw [Filter.EventuallyEq.fderiv_eq hev',
        (R.toContinuousLinearMap.hasFDerivAt.comp x hu_diff_x.hasFDerivAt).fderiv]
    have hsum2 : ∑ i : Fin 3, ‖fderiv ℝ (u ∘ R) x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2 =
        ∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hfd_comp, ContinuousLinearMap.comp_apply]
      change ‖R ((fderiv ℝ u x) (EuclideanSpace.basisFun (Fin 3) ℝ i))‖ ^ 2 = _
      rw [R.norm_map]
    rw [geomScalarPotentialBloch_def, geomScalarPotentialBloch_def]
    simp only [partialDeriv_def]
    change (coeff / 4) * ∑ i : Fin 3,
        ‖fderiv ℝ u (R x) (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2 =
      (coeff / 4) * ∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2
    rw [← hsum1, hsum2]

private lemma fig1_outer_bounds (R₀ : ℝ) (hR₀ : 2 ≤ R₀) (x : EuclideanSpace ℝ (Fin 3))
    (hx : R₀ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2) :
    let B := waveguideField 10 1 1 1
    let z := e2ToComplex !₂[x 0, x 1]
    ‖z‖ ≥ R₀ ∧
    ‖waveguideHolo 10 1 1 z‖ ≤ 20 / ‖z‖ ∧
    geomScalarPotentialBloch 1 B x ≤ 3200 / ‖z‖ ^ 4 ∧
    (1 ≤ ‖B x‖ ∧ ‖B x‖ ^ 2 ≤ 1 + (20 / ‖z‖) ^ 2) := by
  intro B z
  set r : ℝ := ‖z‖
  have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    dsimp only [r, z]; rw [e2ToComplex.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hr_ge : R₀ ≤ r := by nlinarith [norm_nonneg z]
  have hr2 : 2 ≤ r := hR₀.trans hr_ge
  have hr_pos : 0 < r := by linarith
  have hr10_ge : (1024 : ℝ) ≤ r ^ 10 := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ r ^ 10 := pow_le_pow_left₀ (by norm_num) hr2 10
  have hden_lo : (1 / 2 : ℝ) * r ^ 10 ≤ ‖(1 : ℂ) ^ 10 - z ^ 10‖ := by
    have htri := norm_sub_norm_le (z ^ 10) ((1 : ℂ) ^ 10)
    have h1norm : ‖(1 : ℂ) ^ 10‖ = 1 := by simp
    rw [norm_sub_rev, h1norm, norm_pow] at htri
    change r ^ 10 - 1 ≤ _ at htri
    exact (show (1 / 2 : ℝ) * r ^ 10 ≤ r ^ 10 - 1 by linarith only [hr10_ge]).trans htri
  have hz_ne : z ^ 10 ≠ (1 : ℂ) ^ 10 := fun h0 ↦ by
    have h1 : ‖(1 : ℂ) ^ 10 - z ^ 10‖ = 0 := by rw [h0, sub_self, norm_zero]
    rw [h1] at hden_lo
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * r ^ 10 := by positivity
    linarith [hpos, hden_lo]
  have hholo : ‖waveguideHolo 10 1 1 z‖ ≤ 20 / r := by
    have hnm : ‖waveguideHolo 10 1 1 z‖ = 10 * r ^ 9 / ‖(1 : ℂ) ^ 10 - z ^ 10‖ := by
      rw [waveguideHolo_def, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I,
        one_mul, Complex.norm_real, norm_one, Complex.norm_natCast, Complex.ofReal_one]
      norm_num [r]
    rw [hnm]
    calc 10 * r ^ 9 / ‖(1 : ℂ) ^ 10 - z ^ 10‖
        ≤ (10 * r ^ 9) / ((1 / 2 : ℝ) * r ^ 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
      _ = 20 / r := by field_simp [hr_pos.ne']; ring
  have hB_sq := waveguideField_norm_sq (N := 10) (by decide) 1 1 1 hz_ne
  change ‖B x‖ ^ 2 = 1 ^ 2 + ‖waveguideHolo 10 1 1 z‖ ^ 2 at hB_sq
  have hB1 : 1 ≤ ‖B x‖ := by
    have h1 : 1 ≤ ‖B x‖ ^ 2 := by linarith [sq_nonneg ‖waveguideHolo 10 1 1 z‖]
    nlinarith [norm_nonneg (B x)]
  have hB_le : ‖B x‖ ^ 2 ≤ 1 + (20 / r) ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hholo 2
    linarith
  have hfac_le : ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ ≤ 2 * r ^ 10 := by
    have heq9 : ((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10 = (9 : ℂ) + z ^ 10 := by norm_num
    rw [heq9]
    have htri := norm_add_le (9 : ℂ) (z ^ 10)
    rw [Complex.norm_ofNat, norm_pow] at htri
    change ‖(9 : ℂ) + z ^ 10‖ ≤ 9 + r ^ 10 at htri
    linarith
  have hderiv_le : ‖waveguideHoloDeriv 10 1 1 z‖ ≤ 80 / r ^ 2 := by
    have hnm : ‖waveguideHoloDeriv 10 1 1 z‖ =
        10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ /
          ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 := by
      rw [waveguideHoloDeriv_def, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, Complex.norm_I, one_mul, Complex.norm_real, norm_one, Complex.norm_natCast,
        Complex.ofReal_one]
      norm_num [r]
    rw [hnm]
    have hnum : 10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ ≤ 10 * r ^ 8 * (2 * r ^ 10) :=
      mul_le_mul_of_nonneg_left hfac_le (by positivity)
    have hden : ((1 / 2 : ℝ) * r ^ 10) ^ 2 ≤ ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_lo 2
    calc 10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ /
          ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2
        ≤ (10 * r ^ 8 * (2 * r ^ 10)) / ((1 / 2 : ℝ) * r ^ 10) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 80 / r ^ 2 := by field_simp [hr_pos.ne']; ring
  have hvgeom_le : geomScalarPotentialBloch 1 B x ≤ 3200 / r ^ 4 := by
    have hbnd := (waveguide_vgeom_bounds (N := 10) (by decide) 1 1 one_ne_zero
      zero_le_one hz_ne).2
    have hB_sq1 : 1 ≤ ‖B x‖ ^ 2 := by linarith [sq_nonneg ‖waveguideHolo 10 1 1 z‖]
    have hdsq : ‖waveguideHoloDeriv 10 1 1 z‖ ^ 2 ≤ (80 / r ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hderiv_le 2
    have h1 : (1 / 2 : ℝ) * ‖waveguideHoloDeriv 10 1 1 z‖ ^ 2 / ‖B x‖ ^ 2 ≤
        (1 / 2 : ℝ) * (80 / r ^ 2) ^ 2 / 1 :=
      div_le_div₀ (by positivity) (by linarith) one_pos hB_sq1
    have h2 : (1 / 2 : ℝ) * (80 / r ^ 2) ^ 2 / 1 = 3200 / r ^ 4 := by ring
    linarith
  exact ⟨hr_ge, hholo, hvgeom_le, hB1, hB_le⟩

/-- **Section 7 Figure 1 (`geomwaveguide.pdf`, `mainclean.tex:565-576`)**:
For the 10-wire geometric waveguide (`N = 10, a = 1, I = 1, B₀ = 1, coeff = 1, μ = 1/20`):
1. The total effective potential `V = V_dyn + V_geom` equals `-1 / 20` along the axis `(0, 0, z₀)`
   and attains a strict 2D transverse minimum there.
2. On the entire transverse ring `x 0 ^ 2 + x 1 ^ 2 = (3 / 4) ^ 2` inside the wires, `0 < V x`,
   creating a confining barrier strictly above the axial minimum `-1 / 20`.
3. Outside the wires (`x 0 ^ 2 + x 1 ^ 2 ≥ 8 ^ 2`), `V x < 0` falls strictly below the inner
   barrier, and `V x → -1 / 20` as `x 0 ^ 2 + x 1 ^ 2 → ∞`. -/
theorem waveguide_fig1_n10 :
    let B := waveguideField 10 1 1 1
    let V : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ dynPotential (1 / 20) B x + geomScalarPotentialBloch 1 B x
    (∀ z₀ : ℝ, V !₂[0, 0, z₀] = -(1 / 20)) ∧
    (∀ z₀ z₁ : ℝ, ∀ᶠ p in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      V !₂[0, 0, z₀] < V !₂[p 0, p 1, z₁]) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 = (3 / 4) ^ 2 → 0 < V x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), 8 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → V x < 0) ∧
    Filter.Tendsto V (Filter.comap (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2)
      Filter.atTop) (𝓝 (-(1 / 20))) := by
  intro B V
  have hax : ∀ z₀ : ℝ, V !₂[0, 0, z₀] = -(1 / 20) := fun z₀ ↦ by
    have h := waveguide_axis_potential (N := 10) (by decide) one_pos 1 one_ne_zero (1 / 20) 1 z₀
    simpa [V, B] using h
  have hmin := (waveguide_strictLocalMin_transverse (N := 10) (by decide) one_pos one_ne_zero
    one_ne_zero (by norm_num : (0 : ℝ) < 1 / 20) one_pos).2
  have hbar : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 = (3 / 4) ^ 2 → 0 < V x := by
    intro x hx
    set z : ℂ := e2ToComplex !₂[x 0, x 1]
    set r : ℝ := ‖z‖
    have hr_sq : r ^ 2 = (3 / 4) ^ 2 := by
      dsimp only [r, z]; rw [e2ToComplex.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa using hx
    have hr_eq : r = 3 / 4 := by nlinarith [norm_nonneg z]
    have hr10 : r ^ 10 ≤ 1 / 16 := by rw [hr_eq]; norm_num
    have hr8 : (1 / 10 : ℝ) ≤ r ^ 8 := by rw [hr_eq]; norm_num
    have hr9 : r ^ 9 ≤ 1 / 12 := by rw [hr_eq]; norm_num
    have h1norm : ‖(1 : ℂ) ^ 10‖ = 1 := by simp
    have hden_lo : (15 / 16 : ℝ) ≤ ‖(1 : ℂ) ^ 10 - z ^ 10‖ := by
      have htri := norm_sub_norm_le ((1 : ℂ) ^ 10) (z ^ 10)
      rw [h1norm, norm_pow] at htri
      change 1 - r ^ 10 ≤ _ at htri
      exact (show (15 / 16 : ℝ) ≤ 1 - r ^ 10 by linarith only [hr10]).trans htri
    have hden_hi : ‖(1 : ℂ) ^ 10 - z ^ 10‖ ≤ 17 / 16 := by
      have htri := norm_sub_le ((1 : ℂ) ^ 10) (z ^ 10)
      rw [h1norm, norm_pow] at htri
      change _ ≤ 1 + r ^ 10 at htri
      exact htri.trans (by linarith only [hr10])
    have hz_ne : z ^ 10 ≠ (1 : ℂ) ^ 10 := fun h0 ↦ by
      have h1 : ‖(1 : ℂ) ^ 10 - z ^ 10‖ = 0 := by rw [h0, sub_self, norm_zero]
      rw [h1] at hden_lo
      norm_num at hden_lo
    have hholo_le : ‖waveguideHolo 10 1 1 z‖ ≤ 1 := by
      have hnm : ‖waveguideHolo 10 1 1 z‖ = 10 * r ^ 9 / ‖(1 : ℂ) ^ 10 - z ^ 10‖ := by
        rw [waveguideHolo_def, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I,
          one_mul, Complex.norm_real, norm_one, Complex.norm_natCast, Complex.ofReal_one]
        norm_num [r]
      rw [hnm]
      have hnum : 10 * r ^ 9 ≤ 10 * (1 / 12 : ℝ) := by linarith
      calc 10 * r ^ 9 / ‖(1 : ℂ) ^ 10 - z ^ 10‖
          ≤ (10 * (1 / 12 : ℝ)) / (15 / 16 : ℝ) :=
            div_le_div₀ (by norm_num) hnum (by norm_num) hden_lo
        _ ≤ 1 := by norm_num
    have hB_sq_le : ‖B x‖ ^ 2 ≤ 2 := by
      have hsq := waveguideField_norm_sq (N := 10) (by decide) 1 1 1 hz_ne
      change ‖B x‖ ^ 2 = 1 ^ 2 + ‖waveguideHolo 10 1 1 z‖ ^ 2 at hsq
      have hn2 : ‖waveguideHolo 10 1 1 z‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (waveguideHolo 10 1 1 z)]
      linarith
    have hB_le : ‖B x‖ ≤ 2 := by nlinarith [norm_nonneg (B x)]
    have hvdyn_ge : -(1 / 10 : ℝ) ≤ dynPotential (1 / 20) B x := by
      rw [dynPotential_def]; linarith
    have heq9 : ((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10 = (9 : ℂ) + z ^ 10 := by norm_num
    have hfac_ge : (8 : ℝ) ≤ ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ := by
      rw [heq9]
      have htri := norm_sub_norm_le (9 : ℂ) (-z ^ 10)
      rw [sub_neg_eq_add, Complex.norm_ofNat, norm_neg, norm_pow] at htri
      change (9 : ℝ) - r ^ 10 ≤ ‖(9 : ℂ) + z ^ 10‖ at htri
      linarith
    have hderiv_ge : (7 : ℝ) ≤ ‖waveguideHoloDeriv 10 1 1 z‖ := by
      have hnm : ‖waveguideHoloDeriv 10 1 1 z‖ =
          10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ /
            ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 := by
        rw [waveguideHoloDeriv_def, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_pow, Complex.norm_I, one_mul, Complex.norm_real, norm_one, Complex.norm_natCast,
          Complex.ofReal_one]
        norm_num [r]
      rw [hnm]
      have hnum : 8 ≤ 10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ := by
        have h1 : (1 : ℝ) ≤ 10 * r ^ 8 := by linarith
        have h2 : (8 : ℝ) ≤ 1 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ := by linarith
        have h3 : 1 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ ≤
            (10 * r ^ 8) * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        linarith
      have hden : ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 ≤ (17 / 16 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hden_hi 2
      have hden_pos : 0 < ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 := by
        have hp : 0 < ‖(1 : ℂ) ^ 10 - z ^ 10‖ := lt_of_lt_of_le (by norm_num) hden_lo
        positivity
      calc (7 : ℝ) ≤ 8 / (17 / 16 : ℝ) ^ 2 := by norm_num
        _ ≤ 10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ /
            ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 :=
          div_le_div₀ (by positivity) hnum hden_pos hden
    have hvgeom_ge : (49 / 8 : ℝ) ≤ geomScalarPotentialBloch 1 B x := by
      have hbnd := (waveguide_vgeom_bounds (N := 10) (by decide) 1 1 one_ne_zero
        zero_le_one hz_ne).1
      have hB4 : ‖B x‖ ^ 4 ≤ 4 := by
        have hsq := pow_le_pow_left₀ (by positivity) hB_sq_le 2
        linarith [show (‖B x‖ ^ 2) ^ 2 = ‖B x‖ ^ 4 by ring]
      have hB_sq1 : 1 ≤ ‖B x‖ ^ 2 := by
        have hsq := waveguideField_norm_sq (N := 10) (by decide) 1 1 1 hz_ne
        change ‖B x‖ ^ 2 = 1 ^ 2 + ‖waveguideHolo 10 1 1 z‖ ^ 2 at hsq
        linarith [sq_nonneg ‖waveguideHolo 10 1 1 z‖]
      have hBx_pos : 0 < ‖B x‖ ^ 4 := by
        have h1 : 1 ≤ ‖B x‖ ^ 4 := by nlinarith
        linarith
      have hcoef : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) * (1 ^ 2 / ‖B x‖ ^ 4) := by
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hBx_pos hB4
        linarith
      have hdsq : (49 : ℝ) ≤ ‖waveguideHoloDeriv 10 1 1 z‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hderiv_ge 2; norm_num at h; exact h
      have hmul := mul_le_mul hcoef hdsq (by norm_num) (by positivity)
      linarith
    dsimp only [V]; linarith
  have hfall : ∀ x : EuclideanSpace ℝ (Fin 3), 8 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → V x < 0 := by
    intro x hx
    set z := e2ToComplex !₂[x 0, x 1]
    set r := ‖z‖
    have ⟨hr_ge, _, _, hB1, _⟩ := fig1_outer_bounds 8 (by norm_num) x hx
    have hr10_ge : (1000 : ℝ) ≤ r ^ 10 := by
      calc (1000 : ℝ) ≤ 8 ^ 10 := by norm_num
        _ ≤ r ^ 10 := pow_le_pow_left₀ (by norm_num) hr_ge 10
    have hr_pos : 0 < r := by linarith
    have hden_lo : (999 / 1000 : ℝ) * r ^ 10 ≤ ‖(1 : ℂ) ^ 10 - z ^ 10‖ := by
      have htri := norm_sub_norm_le (z ^ 10) ((1 : ℂ) ^ 10)
      have h1norm : ‖(1 : ℂ) ^ 10‖ = 1 := by simp
      rw [norm_sub_rev, h1norm, norm_pow] at htri
      change r ^ 10 - 1 ≤ _ at htri
      exact (show (999 / 1000 : ℝ) * r ^ 10 ≤ r ^ 10 - 1 by linarith only [hr10_ge]).trans htri
    have heq9 : ((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10 = (9 : ℂ) + z ^ 10 := by norm_num
    have hfac_le : ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ ≤ (1009 / 1000 : ℝ) * r ^ 10 := by
      rw [heq9]
      have htri := norm_add_le (9 : ℂ) (z ^ 10)
      rw [Complex.norm_ofNat, norm_pow] at htri
      change ‖(9 : ℂ) + z ^ 10‖ ≤ 9 + r ^ 10 at htri
      linarith
    have hz_ne : z ^ 10 ≠ (1 : ℂ) ^ 10 := fun h0 ↦ by
      have h1 : ‖(1 : ℂ) ^ 10 - z ^ 10‖ = 0 := by rw [h0, sub_self, norm_zero]
      rw [h1] at hden_lo
      have hpos : (0 : ℝ) < (999 / 1000 : ℝ) * r ^ 10 := by positivity
      linarith [hpos, hden_lo]
    have hderiv_le : ‖waveguideHoloDeriv 10 1 1 z‖ ≤ 14 / r ^ 2 := by
      have hnm : ‖waveguideHoloDeriv 10 1 1 z‖ =
          10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ /
            ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 := by
        rw [waveguideHoloDeriv_def, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_pow, Complex.norm_I, one_mul, Complex.norm_real, norm_one, Complex.norm_natCast,
          Complex.ofReal_one]
        norm_num [r]
      rw [hnm]
      have hnum : 10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ ≤
          10 * r ^ 8 * ((1009 / 1000 : ℝ) * r ^ 10) :=
        mul_le_mul_of_nonneg_left hfac_le (by positivity)
      have hden : ((999 / 1000 : ℝ) * r ^ 10) ^ 2 ≤ ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_lo 2
      calc 10 * r ^ 8 * ‖((9 : ℕ) : ℂ) * (1 : ℂ) ^ 10 + z ^ 10‖ /
            ‖(1 : ℂ) ^ 10 - z ^ 10‖ ^ 2
          ≤ (10 * r ^ 8 * ((1009 / 1000 : ℝ) * r ^ 10)) / ((999 / 1000 : ℝ) * r ^ 10) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (10 * (1009 / 1000 : ℝ) / (999 / 1000 : ℝ) ^ 2) / r ^ 2 := by
            field_simp [hr_pos.ne']
        _ ≤ 14 / r ^ 2 := by
            refine div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hderiv_64 : ‖waveguideHoloDeriv 10 1 1 z‖ ≤ 14 / 64 := by
      have hr2_ge : (64 : ℝ) ≤ r ^ 2 := by nlinarith
      exact hderiv_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr2_ge)
    have hvgeom_le : geomScalarPotentialBloch 1 B x < 1 / 40 := by
      have hbnd := (waveguide_vgeom_bounds (N := 10) (by decide) 1 1 one_ne_zero
        zero_le_one hz_ne).2
      have hB2 : 1 ≤ ‖B x‖ ^ 2 := by nlinarith
      have hdsq : ‖waveguideHoloDeriv 10 1 1 z‖ ^ 2 ≤ (14 / 64 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hderiv_64 2
      have h1 : (1 / 2 : ℝ) * ‖waveguideHoloDeriv 10 1 1 z‖ ^ 2 / ‖B x‖ ^ 2 ≤
          (1 / 2 : ℝ) * (14 / 64 : ℝ) ^ 2 / 1 :=
        div_le_div₀ (by positivity) (by linarith) one_pos hB2
      linarith [hbnd, h1, show (1 / 2 : ℝ) * (14 / 64 : ℝ) ^ 2 / 1 < 1 / 40 by norm_num]
    have hvdyn_le : dynPotential (1 / 20) B x ≤ -(1 / 20) := by
      rw [dynPotential_def]; linarith
    dsimp only [V]; linarith
  have htend : Filter.Tendsto V
      (Filter.comap (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) Filter.atTop)
      (𝓝 (-(1 / 20))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min 1 ε
    have hη_pos : 0 < η := lt_min one_pos hε
    let R₁ : ℝ := max 2 (max (40 / η) (100 / Real.sqrt η))
    have hR₁_2 : 2 ≤ R₁ := le_max_left _ _
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.2 ⟨R₁ ^ 2, fun s hs x hxs ↦ ?_⟩
    have hx_ge : R₁ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := hxs.symm ▸ hs
    have ⟨hr_ge, _, hvgeom_le, hB1, hB_le⟩ := fig1_outer_bounds R₁ hR₁_2 x hx_ge
    set r := ‖e2ToComplex !₂[x 0, x 1]‖
    have hr_pos : 0 < r := by linarith
    have h40_r : 40 / η ≤ r := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hr_ge
    have h100_r : 100 / Real.sqrt η ≤ r :=
      (le_max_right _ _ |>.trans (le_max_right _ _)).trans hr_ge
    have hB_gap : (20 / r) ^ 2 ≤ η / 2 := by
      have h1 : 20 / r ≤ η / 2 := by
        rw [div_le_div_iff₀ hr_pos two_pos]
        have hmul : 40 ≤ r * η := (div_le_iff₀ hη_pos).mp h40_r
        linarith [show η * r = r * η by ring]
      have h2 : (20 / r) ^ 2 ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (η / 2) ^ 2 ≤ η / 2 := by
        have hle1 : η / 2 ≤ 1 := by linarith [min_le_left (1 : ℝ) ε]
        nlinarith [hη_pos]
      exact h2.trans h3
    have hB_diff : ‖B x‖ - 1 < ε / 2 := by
      have hsq : ‖B x‖ ^ 2 - 1 ≤ η / 2 := by linarith
      have hprod : (‖B x‖ - 1) * (‖B x‖ + 1) ≤ η / 2 := by linarith [hsq]
      have h2 : 2 ≤ ‖B x‖ + 1 := by linarith
      have hsub_nn : 0 ≤ ‖B x‖ - 1 := sub_nonneg.mpr hB1
      have hle : (‖B x‖ - 1) * 2 ≤ η / 2 := by nlinarith
      have hle_eta : ‖B x‖ - 1 ≤ η / 4 := by linarith
      linarith [min_le_right (1 : ℝ) ε]
    have hvgeom_small : geomScalarPotentialBloch 1 B x < ε / 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) h100_r 2
      rw [div_pow, Real.sq_sqrt hη_pos.le] at hsq
      have hr2_ge_eta : 100 ^ 2 ≤ η * r ^ 2 := by
        have hmul := (div_le_iff₀ hη_pos).mp hsq
        linarith [show η * r ^ 2 = r ^ 2 * η by ring]
      have hr4 : 3200 / r ^ 4 < ε / 2 := by
        have hr2_1 : 1 ≤ r ^ 2 := by nlinarith [hR₁_2.trans hr_ge]
        have hr4_eta : 100 ^ 2 ≤ η * r ^ 4 := by
          have h1 : 100 ^ 2 * 1 ≤ (η * r ^ 2) * r ^ 2 :=
            mul_le_mul hr2_ge_eta hr2_1 zero_le_one (by positivity)
          linarith [show (η * r ^ 2) * r ^ 2 = η * r ^ 4 by ring]
        have h2 : 3200 < (ε / 2) * r ^ 4 := by
          have hηε : η ≤ ε := min_le_right _ _
          have hr4_pos : 0 < r ^ 4 := by positivity
          calc (3200 : ℝ) < 100 ^ 2 / 2 := by norm_num
            _ ≤ (η * r ^ 4) / 2 := by linarith
            _ = (η / 2) * r ^ 4 := by ring
            _ ≤ (ε / 2) * r ^ 4 := mul_le_mul_of_nonneg_right (by linarith) hr4_pos.le
        exact (div_lt_iff₀ (by positivity)).mpr h2
      exact hvgeom_le.trans_lt hr4
    have hV_abs : |V x - (-(1 / 20 : ℝ))| < ε := by
      have heq : V x - (-(1 / 20 : ℝ)) = -(1 / 20 : ℝ) * (‖B x‖ - 1) +
          geomScalarPotentialBloch 1 B x := by
        dsimp only [V]; rw [dynPotential_def]; ring
      rw [heq]
      have hdyn_abs : |-(1 / 20 : ℝ) * (‖B x‖ - 1)| < ε / 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
          abs_of_nonneg (sub_nonneg.mpr hB1)]
        linarith [hB_diff]
      have hvg_nn : 0 ≤ geomScalarPotentialBloch 1 B x := by
        have hr_nz : (e2ToComplex !₂[x 0, x 1]) ^ 10 ≠ (1 : ℂ) ^ 10 := by
          have hr2 : 2 ≤ r := hR₁_2.trans hr_ge
          have hr10 : (1024 : ℝ) ≤ r ^ 10 := by
            calc (1024 : ℝ) = 2 ^ 10 := by norm_num
              _ ≤ r ^ 10 := pow_le_pow_left₀ (by norm_num) hr2 10
          intro h0
          have hn := congrArg norm h0
          rw [norm_pow, norm_pow, norm_one] at hn
          change r ^ 10 = 1 ^ 10 at hn; linarith
        exact le_trans (by positivity)
          (waveguide_vgeom_bounds (N := 10) (by decide) 1 1 one_ne_zero
            zero_le_one hr_nz).1
      have hvg_abs : |geomScalarPotentialBloch 1 B x| < ε / 2 := by
        rwa [abs_of_nonneg hvg_nn]
      calc |-(1 / 20 : ℝ) * (‖B x‖ - 1) + geomScalarPotentialBloch 1 B x|
          ≤ |-(1 / 20 : ℝ) * (‖B x‖ - 1)| + |geomScalarPotentialBloch 1 B x| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdyn_abs hvg_abs
        _ = ε := add_halves ε
    rwa [Real.dist_eq]
  exact ⟨hax, hmin, hbar, hfall, htend⟩

end Papers.arxiv_2208_03001
