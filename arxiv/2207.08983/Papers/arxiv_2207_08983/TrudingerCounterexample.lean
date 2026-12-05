module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, "Uniform entropy
   and energy bounds for fully non-linear equations", arXiv:2207.08983 (v1),
   https://arxiv.org/abs/2207.08983. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
public import Papers.arxiv_2207_08983.Operator

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Counterexample to Entropy-Independent Trudinger Exponent in Theorem 1

On `(OnePoint ℂ, OnePoint.fubiniStudyForm)` ($n = 1$) with the Monge–Ampère operator (`γ = 1`),
`ω = ω_FS` (`κ = 1`), `c_ω = 1`, `p = 1/2`, and `q = 2`, the smooth Kähler potentials
`φ_{m,ε}(z) = (m / (2π)) log((|z|² + ε²) / (1 + |z|²))`, `φ_{m,ε}(∞) = 0` show that for every
fixed `α > 0`, there is `K > 0` such that `∫ exp(α (-φ)^2) ω_FS` is unbounded while
`Ent_{1/2}(e^F) ≤ K`. Thus `α` in Theorem 1 must depend on `K`.
All proofs use only standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_08983

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal Manifold Pointwise RealInnerProductSpace Topology
  TauCeti.ComplexManifold

private lemma continuous_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {g : X → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma altMap_eq_smul_of_apply_one_I (A B : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (h : A ![1, Complex.I] = c * B ![1, Complex.I]) : A = c • B := by
  ext v
  have hb : (Complex.basisOneI : Fin 2 → ℂ) = ![1, Complex.I] := by
    ext i; fin_cases i <;> simp [Complex.basisOneI]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul A Complex.basisOneI v,
    ContinuousAlternatingMap.apply_eq_det_mul B Complex.basisOneI v, hb, h]; ring

private lemma contDiff_log_affine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ Real.log (a * ‖z‖ ^ 2 + b)) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ) |>.add contDiff_const).log fun z ↦ by positivity

private lemma re_leviForm_log_affine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (leviForm (fun w : ℂ ↦ Real.log (a * ‖w‖ ^ 2 + b)) z 1 1).re =
      a * b / (a * ‖z‖ ^ 2 + b) ^ 2 := by
  let h : ℂ → ℝ := fun w ↦ a * ‖w‖ ^ 2 + b; have hh_pos : 0 < h z := by positivity
  have hcomp := leviForm_scalar_comp_apply ((Real.contDiffAt_log.mpr hh_pos.ne').of_le le_top)
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const).contDiffAt :
      ContDiffAt ℝ 2 h z) (1 : ℂ) (1 : ℂ)
  have hderiv2 : iteratedDeriv 2 Real.log (h z) = -((h z) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Real.log = Inv.inv from funext
      Real.deriv_log, (hasDerivAt_inv hh_pos.ne').deriv]
  have hlevi_h : leviForm h z 1 1 = (a : ℂ) := by
    have hc1 : ContDiffAt ℝ 2 (a • fun w : ℂ ↦ ‖w‖ ^ 2) z :=
      (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
    have hconst : leviForm (fun _ : ℂ ↦ b) z 1 1 = 0 := by
      apply Complex.ext <;> simp [re_leviForm_apply, im_leviForm_apply]
    rw [show h = a • (fun w : ℂ ↦ ‖w‖ ^ 2) + fun _ : ℂ ↦ b from rfl,
      leviForm_add hc1 contDiff_const.contDiffAt, LinearMap.add_apply, LinearMap.add_apply,
      hconst, add_zero, leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      TauCeti.leviForm_norm_sq]; simp
  have hfderiv_h (v : ℂ) : fderiv ℝ h z v = 2 * a * inner ℝ z v := by
    have h1 := (((hasFDerivAt_id (𝕜 := ℝ) z).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) z)).const_mul
      a).add_const b
    rw [show h = fun t : ℂ ↦ a * ⟪id t, id t⟫ + b from funext fun t ↦ by simp [h], h1.fderiv]
    simp [fderivInnerCLM_apply, real_inner_comm]; ring
  have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ h z) 1 = 2 * (a : ℂ) * conj z := by
    rw [StrongDual.extendRCLike_apply]; simp only [hfderiv_h, smul_eq_mul, mul_one, Complex.inner]
    apply Complex.ext <;> simp
  have hval : leviForm (Real.log ∘ h) z 1 1 =
      (((h z)⁻¹ * a + (-((h z) ^ 2)⁻¹) * (a ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [hcomp, Real.deriv_log (h z), hderiv2, hlevi_h, hext]
    have hnorm : z * conj z = ((‖z‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [show conj (2 * (a : ℂ) * conj z) * (2 * (a : ℂ) * conj z) =
        ((4 * a ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, map_ofNat]
      push_cast; linear_combination (4 * (a : ℂ) ^ 2) * hnorm]; push_cast; ring
  change (leviForm (Real.log ∘ h) z 1 1).re = a * b / (a * ‖z‖ ^ 2 + b) ^ 2
  rw [hval, Complex.ofReal_re]; dsimp only [h]; field_simp [hh_pos.ne']; ring

private def potential (m ε : ℝ) : OnePoint ℂ → ℝ
  | (z : ℂ) => (m / (2 * Real.pi)) * Real.log ((‖z‖ ^ 2 + ε ^ 2) / (1 + ‖z‖ ^ 2))
  | OnePoint.infty => 0

private def density (m ε : ℝ) : OnePoint ℂ → ℝ
  | (z : ℂ) => (1 - m) + m * ε ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2
  | OnePoint.infty => (1 - m) + m * ε ^ 2

private lemma potential_comp_invChart_symm (m ε : ℝ) :
    potential m ε ∘ OnePoint.invChart.symm =
      fun w : ℂ ↦ (m / (2 * Real.pi)) * Real.log ((ε ^ 2 * ‖w‖ ^ 2 + 1) / (‖w‖ ^ 2 + 1)) := by
  funext w; by_cases hw : w = 0
  · subst hw; simp [potential]
  · simp only [Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hw, potential, norm_inv]
    congr 2; field_simp [norm_ne_zero_iff.mpr hw]; ring

private lemma contMDiff_potential (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (potential m ε) := by
  have hdiff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ContDiff ℝ ∞ (fun w : ℂ ↦
      (m / (2 * Real.pi)) * (Real.log (a * ‖w‖ ^ 2 + b) - Real.log (1 * ‖w‖ ^ 2 + 1))) :=
    contDiff_const.mul
      ((contDiff_log_affine ha hb).sub (contDiff_log_affine zero_lt_one zero_lt_one))
  intro x; induction x using OnePoint.rec with
  | coe z =>
    refine ((hdiff zero_lt_one (sq_pos_of_pos hε)).comp_contMDiffAt (I := 𝓘(ℝ, ℂ))
      (contMDiffAt_extChartAt (x := (z : OnePoint ℂ)))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ (z : OnePoint ℂ)).open_source.mem_nhds
      (mem_chart_source ℂ (z : OnePoint ℂ))] with y hy
    induction y using OnePoint.rec with
    | infty => simp at hy
    | coe w =>
      simp only [Function.comp_apply, extChartAt_coe, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe, one_mul, potential, modelWithCornersSelf_coe, id_eq]
      rw [Real.log_div (by positivity) (by positivity), add_comm (1 : ℝ)]
  | infty =>
    refine ((hdiff (sq_pos_of_pos hε) zero_lt_one).comp_contMDiffAt (I := 𝓘(ℝ, ℂ))
      (contMDiffAt_extChartAt (x := (OnePoint.infty : OnePoint ℂ)))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ (OnePoint.infty : OnePoint ℂ)).open_source.mem_nhds
      (mem_chart_source ℂ (OnePoint.infty : OnePoint ℂ))] with y hy
    have hleft : OnePoint.invChart.symm (OnePoint.invChart y) = y := by
      rw [OnePoint.chartAt_infty] at hy; exact OnePoint.invChart.left_inv hy
    have hval := congrFun (potential_comp_invChart_symm m ε) (OnePoint.invChart y)
    simp only [Function.comp_apply, hleft] at hval
    rw [Function.comp_apply, show extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) y =
      OnePoint.invChart y by simp [extChartAt, OnePoint.chartAt_infty],
      hval, one_mul, Real.log_div (by positivity) (by positivity)]

private lemma continuous_density (m : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (density m ε) := by
  rw [continuous_iff_continuousAt]; intro x; induction x using OnePoint.rec with
  | coe z =>
    have hc : Continuous fun w : ℂ ↦
        (1 - m) + m * ε ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 := by
      fun_prop (disch := intro w; positivity)
    refine (hc.continuousAt.comp (OnePoint.affineChart.continuousAt (by simp))).congr ?_
    filter_upwards [OnePoint.affineChart.open_source.mem_nhds (by simp : (z : OnePoint ℂ) ∈ _)]
      with y hy
    induction y using OnePoint.rec with | infty => simp at hy | coe w => simp [density]
  | infty =>
    have hc : Continuous fun w : ℂ ↦
        (1 - m) + m * ε ^ 2 * (‖w‖ ^ 2 + 1) ^ 2 / (1 + ε ^ 2 * ‖w‖ ^ 2) ^ 2 := by
      fun_prop (disch := intro w; positivity)
    refine (hc.continuousAt.comp (OnePoint.invChart.continuousAt (by simp))).congr ?_
    filter_upwards [OnePoint.invChart.open_source.mem_nhds
      (by simp : (OnePoint.infty : OnePoint ℂ) ∈ _)] with y hy
    induction y using OnePoint.rec with
    | infty => simp [density]
    | coe w =>
      have hw : w ≠ 0 := by rintro rfl; simp at hy
      simp only [Function.comp_apply, OnePoint.invChart_coe, norm_inv, density]
      congr 1; field_simp [norm_ne_zero_iff.mpr hw]

private lemma re_leviForm_scaled_diff {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (leviForm (c • ((fun w : ℂ ↦ Real.log (a * ‖w‖ ^ 2 + b)) +
        ((-1 : ℝ) • fun w : ℂ ↦ Real.log (1 * ‖w‖ ^ 2 + 1)))) z 1 1).re =
      c * (a * b / (a * ‖z‖ ^ 2 + b) ^ 2 - 1 / (1 * ‖z‖ ^ 2 + 1) ^ 2) := by
  have hc2 : ContDiffAt ℝ 2 ((-1 : ℝ) • fun w : ℂ ↦ Real.log (1 * ‖w‖ ^ 2 + 1)) z :=
    ((contDiff_log_affine zero_lt_one zero_lt_one).const_smul (-1 : ℝ)).contDiffAt.of_le (by simp)
  rw [leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    leviForm_add ((contDiff_log_affine ha hb).contDiffAt.of_le (by simp)) hc2,
    LinearMap.add_apply, LinearMap.add_apply, leviForm_smul, LinearMap.smul_apply,
    LinearMap.smul_apply]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    zero_mul, sub_zero]
  rw [re_leviForm_log_affine ha hb z, re_leviForm_log_affine zero_lt_one zero_lt_one z]; ring

private lemma c2PerturbedFormAt_potential (m : ℝ) {ε : ℝ} (hε : 0 < ε) (x : OnePoint ℂ) :
    c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm (potential m ε) x =
      density m ε x • OnePoint.fubiniStudyForm.1 x := by
  let A : ℂ [⋀^Fin 2]→L[ℝ] ℝ := c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm (potential m ε) x
  let B : ℂ [⋀^Fin 2]→L[ℝ] ℝ := OnePoint.fubiniStudyForm.1 x
  let D : ℂ [⋀^Fin 2]→L[ℝ] ℝ := c2IDelDelBarAt ℂ (potential m ε) x
  change A = density m ε x • B; refine altMap_eq_smul_of_apply_one_I A B (density m ε x) ?_
  let v1 : TangentSpace 𝓘(ℝ, ℂ) x := show ℂ from 1
  let vI : TangentSpace 𝓘(ℝ, ℂ) x := show ℂ from Complex.I
  have hJ : (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x v1 : ℂ) =
      Complex.I := by
    simpa [v1] using SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ)
      (M := OnePoint ℂ) x v1
  have hdd : D ![1, Complex.I] = 2 * (leviForm (potential m ε ∘ (extChartAt 𝓘(ℂ, ℂ) x).symm)
      (extChartAt 𝓘(ℂ, ℂ) x x) 1 1).re := by
    have h0 := c2IDelDelBarAt_apply_J (E := ℂ) (potential m ε) x v1
    change D ![(1 : ℂ), (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x v1 : ℂ)] =
      2 * (leviForm (potential m ε ∘ (extChartAt 𝓘(ℂ, ℂ) x).symm)
        (extChartAt 𝓘(ℂ, ℂ) x x) (1 : ℂ) (1 : ℂ)).re at h0
    rwa [hJ] at h0
  rw [show A ![1, Complex.I] = B ![1, Complex.I] + D ![1, Complex.I] from rfl, hdd,
    show B ![1, Complex.I] = SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm x v1 vI from
      (SmoothBundleForm.eval₂_apply OnePoint.fubiniStudyForm x v1 vI).symm]
  induction x using OnePoint.rec with
  | coe z =>
    have hcomp : potential m ε ∘ (extChartAt 𝓘(ℂ, ℂ) (z : OnePoint ℂ)).symm =
        (m / (2 * Real.pi)) • ((fun w : ℂ ↦ Real.log (1 * ‖w‖ ^ 2 + ε ^ 2)) +
          ((-1 : ℝ) • fun w : ℂ ↦ Real.log (1 * ‖w‖ ^ 2 + 1))) := by
      funext w
      simp only [Function.comp_apply, extChartAt_coe_symm, OnePoint.chartAt_coe,
        OnePoint.affineChart_symm_apply, modelWithCornersSelf_coe_symm, id_eq, potential,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
      rw [Real.log_div (by positivity) (by positivity), add_comm (1 : ℝ)]; ring
    rw [hcomp, show extChartAt 𝓘(ℂ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z by
      simp [extChartAt, OnePoint.chartAt_coe],
      re_leviForm_scaled_diff zero_lt_one (sq_pos_of_pos hε) z,
      show SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm (z : OnePoint ℂ) v1 vI =
        (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ by simp [v1, vI, OnePoint.fubiniStudyDensity_def]]
    dsimp only [density]; simp only [one_mul]
    field_simp [Real.pi_ne_zero, show (1 + ‖z‖ ^ 2) ^ 2 ≠ 0 by positivity,
      show (‖z‖ ^ 2 + ε ^ 2) ^ 2 ≠ 0 by positivity]; ring
  | infty =>
    have hcomp : potential m ε ∘ (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm =
        (m / (2 * Real.pi)) • ((fun w : ℂ ↦ Real.log (ε ^ 2 * ‖w‖ ^ 2 + 1)) +
          ((-1 : ℝ) • fun w : ℂ ↦ Real.log (1 * ‖w‖ ^ 2 + 1))) := by
      funext w; have hval := congrFun (potential_comp_invChart_symm m ε) w
      simp only [Function.comp_apply] at hval
      rw [Function.comp_apply, show (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm w =
        OnePoint.invChart.symm w by simp [extChartAt, OnePoint.chartAt_infty], hval,
        Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, one_mul,
        Real.log_div (by positivity) (by positivity)]; ring
    rw [hcomp, show extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)
      (OnePoint.infty : OnePoint ℂ) = 0 by simp [extChartAt, OnePoint.chartAt_infty],
      re_leviForm_scaled_diff (sq_pos_of_pos hε) zero_lt_one 0,
      show SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm (OnePoint.infty : OnePoint ℂ) v1 vI =
        Real.pi⁻¹ by simp [v1, vI]]
    dsimp only [density]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, one_pow, div_one, mul_one]; field_simp [Real.pi_ne_zero]; ring

private lemma density_pos {m ε : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hε : 0 < ε) (x : OnePoint ℂ) :
    0 < density m ε x := by
  induction x using OnePoint.rec with
  | coe z =>
    dsimp only [density]
    linarith [show 0 < m * ε ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2 by positivity]
  | infty => dsimp only [density]; linarith [show 0 < m * ε ^ 2 by positivity]

private lemma density_eq_convex (m ε : ℝ) (x : OnePoint ℂ) :
    density m ε x = (1 - m) + m * density 1 ε x := by
  induction x using OnePoint.rec <;> (dsimp only [density]; ring)

private lemma density_one_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : OnePoint ℂ) :
    density 1 ε x ≤ 1 / ε ^ 2 := by
  have hsq : ε ^ 2 ≤ 1 := by nlinarith
  induction x using OnePoint.rec with
  | coe z =>
    dsimp only [density]; rw [sub_self, zero_add, one_mul, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith [pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg ‖z‖] :
      ε ^ 2 * (1 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 + ε ^ 2) 2,
      show ε ^ 2 * (1 + ‖z‖ ^ 2) ^ 2 * ε ^ 2 = (ε ^ 2 * (1 + ‖z‖ ^ 2)) ^ 2 by ring]
  | infty =>
    dsimp only [density]; rw [sub_self, zero_add, one_mul, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]

private lemma relEigenvalues_smul_fubiniStudy (x : OnePoint ℂ) (c : ℝ)
    (hA : ∀ u w : TangentSpace 𝓘(ℝ, ℂ) x, (c • OnePoint.fubiniStudyForm.1 x)
        ![SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x u,
          SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x w] =
        (c • OnePoint.fubiniStudyForm.1 x) ![u, w]) :
    relEigenvalues OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) x
      (c • OnePoint.fubiniStudyForm.1 x) hA = fun _ ↦ c := by
  let hωFS := OnePoint.isKahler_fubiniStudyForm; let _ := kahlerRiemannianBundle hωFS
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, ℂ) x) := kahlerTangentInnerProductSpace hωFS x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, ℂ) x) := kahlerTangent_finiteDimensional hωFS x
  let hnT := finrank_complex_tangent hωFS (Module.finrank_self ℂ) x
  let hsymm := relEndo_isSymmetric hωFS x (c • OnePoint.fubiniStudyForm.1 x) hA
  let e := hsymm.eigenvectorBasis hnT
  have hT (u : TangentSpace 𝓘(ℝ, ℂ) x) :
      relEndo hωFS x (c • OnePoint.fubiniStudyForm.1 x) hA u = (c : ℂ) • u := by
    apply ext_inner_right ℝ; intro v
    rw [relEndo_inner_real, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ← Complex.coe_algebraMap, algebraMap_smul, real_inner_smul_left]
    congr 1; rw [← SmoothBundleForm.eval₂_apply]
    exact (hωFS.toContMDiffRiemannianMetric_inner x u v).symm
  funext j; have heig := hsymm.apply_eigenvectorBasis hnT j
  change relEndo hωFS x (c • OnePoint.fubiniStudyForm.1 x) hA (e j) =
    ((relEigenvalues hωFS (Module.finrank_self ℂ) x (c • OnePoint.fubiniStudyForm.1 x) hA j :
      ℝ) : ℂ) • e j at heig
  rw [hT (e j)] at heig
  exact Complex.ofReal_injective (smul_left_injective ℂ (e.orthonormal.ne_zero j) heig).symm

private lemma integral_density_eq_totalVol {m ε : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hε : 0 < ε) :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    ∫ x : OnePoint ℂ, density m ε x ∂OnePoint.isKahler_fubiniStudyForm.kahlerVolMeasure =
      (OnePoint.isKahler_fubiniStudyForm.kahlerVolMeasure Set.univ).toReal := by
  intro _ _; let hωFS := OnePoint.isKahler_fubiniStudyForm; let hn := Module.finrank_self ℂ
  let φs : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨potential m ε, contMDiff_potential m hε⟩
  have hpert (x : OnePoint ℂ) : (OnePoint.fubiniStudyForm.perturbedForm φs).1 x =
      density m ε x • OnePoint.fubiniStudyForm.1 x := by
    rw [← c2PerturbedFormAt_eq_perturbedForm]; exact c2PerturbedFormAt_potential m hε x
  have hmem : φs ∈ OnePoint.fubiniStudyForm.kahlerPotentials := by
    rw [SmoothTwoForm.mem_kahlerPotentials_iff, SmoothTwoForm.tames_iff]; intro x v hv
    rw [SmoothBundleForm.eval₂_apply, hpert x, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ← SmoothBundleForm.eval₂_apply]
    exact mul_pos (density_pos hm0 hm1 hε x) (SmoothTwoForm.tames_iff.mp hωFS.tames x v hv)
  let τ := OnePoint.fubiniStudyForm.perturbedForm φs
  have hτ : τ.IsKahler ℂ := hωFS.isKahler_perturbedForm_of_mem hmem
  have hratio (x : OnePoint ℂ) : hωFS.maRatio τ hn x = density m ε x := by
    apply hωFS.maRatio_eq_of_wedgePow_eq hn; intro y
    change (τ.wedgePow 1).1 y = density m ε y • (OnePoint.fubiniStudyForm.wedgePow 1).1 y
    rw [SmoothForm.wedgePow_one_twoForm, SmoothForm.wedgePow_one_twoForm]; exact hpert y
  have hmass := hωFS.kahlerVolMeasure_perturbed_univ hn Nat.zero_lt_one hmem
  rw [hωFS.kahlerVolMeasure_eq_withDensity_maRatio hτ hn,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ (density_pos hm0 hm1 hε x).le)
    (continuous_integrable (continuous_density m hε)).aestronglyMeasurable,
    show ∫⁻ x, ENNReal.ofReal (density m ε x) ∂hωFS.kahlerVolMeasure =
      hωFS.kahlerVolMeasure Set.univ by simpa only [hratio] using hmass]

private lemma exists_ball_measure_lower_bound :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c * ε ^ 2 ≤ (OnePoint.isKahler_fubiniStudyForm.kahlerVolMeasure
        (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) ε)).toReal := by
  intro _ _; let hωFS := OnePoint.isKahler_fubiniStudyForm
  let gFS := hωFS.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun x : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨gFS.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℂ (fun x : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContinuousRiemannianBundle gFS.toContinuousRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ
      (fun x : OnePoint ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) := Bundle.instIsContMDiffRiemannianBundle gFS
  let α : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)
  let dens : ℂ → ℝ := fun z ↦ chartVolumeDensity (I := 𝓘(ℝ, ℂ)) α (z : OnePoint ℂ)
  have hmem (z : ℂ) : (z : OnePoint ℂ) ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).baseSet := by
    simp [α, TangentBundle.trivializationAt_baseSet, OnePoint.chartAt_coe]
  have hdens_cont : Continuous dens := continuous_iff_continuousAt.mpr fun z ↦
    ((contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, ℂ)) (n := ∞) α).continuousOn.continuousAt
      ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) α).open_baseSet.mem_nhds (hmem z))).comp
        (OnePoint.contMDiff_coe (𝕜 := ℂ)).continuous.continuousAt
  obtain ⟨z₀, -, hz₀_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) hdens_cont.continuousOn
  have hc0_pos : 0 < dens z₀ := chartVolumeDensity_pos α (hmem z₀)
  let _ : MeasurableSpace ℂ := borel ℂ; let _ : BorelSpace ℂ := ⟨rfl⟩
  let μH : Measure ℂ := (Module.finBasis ℝ ℂ).addHaar
  refine ⟨dens z₀ * (μH (Metric.ball (0 : ℂ) 1)).toReal,
    mul_pos hc0_pos (ENNReal.toReal_pos (isOpen_ball.measure_pos μH
      (Metric.nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne), fun ε hε0 hε1 ↦ ?_⟩
  have hmeas_eq : hωFS.kahlerVolMeasure (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) ε) =
      ∫⁻ z in Metric.ball (0 : ℂ) ε, ENNReal.ofReal (dens z) ∂μH := by
    rw [hωFS.kahlerVolMeasure_eq_riemannianVolume,
      show ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) ε = (extChartAt 𝓘(ℝ, ℂ) α).source ∩
        (extChartAt 𝓘(ℝ, ℂ) α) ⁻¹' Metric.ball (0 : ℂ) ε by
          ext x; induction x using OnePoint.rec <;> simp [α, OnePoint.chartAt_coe],
      ← setLIntegral_one, setLIntegral_riemannianVolume_inter_preimage (I := 𝓘(ℝ, ℂ)) α
        (Ω := Metric.ball (0 : ℂ) ε) isOpen_ball (by simp [α, OnePoint.chartAt_coe]) (fun _ ↦ 1)]
    exact setLIntegral_congr_fun measurableSet_ball fun z _ ↦ by
      simp [α, dens, extChartAt, OnePoint.chartAt_coe]
  have hlb : ENNReal.ofReal (dens z₀) * μH (Metric.ball (0 : ℂ) ε) ≤
      hωFS.kahlerVolMeasure (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) ε) := by
    rw [hmeas_eq, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal
      (hz₀_min (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans hε1)))
  have hscale : μH (Metric.ball (0 : ℂ) ε) =
      ENNReal.ofReal (ε ^ 2) * μH (Metric.ball (0 : ℂ) 1) := by
    have hball : Metric.ball (0 : ℂ) ε = ε • Metric.ball (0 : ℂ) 1 := by
      ext z; simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
      refine ⟨fun hz ↦ ⟨ε⁻¹ • z, ?_, by rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]⟩,
        fun ⟨w, hw, hwz⟩ ↦ by subst hwz; rw [norm_smul, Real.norm_of_nonneg hε0.le]; nlinarith⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
      exact (inv_mul_lt_iff₀ hε0).mpr (by simpa using hz)
    rw [hball, Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg ε)]
  rw [hscale] at hlb; have hle_real := ENNReal.toReal_mono (measure_ne_top _ _) hlb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0_pos.le,
    ENNReal.toReal_ofReal (sq_nonneg ε)] at hle_real; linarith

/-- Counterexample on `(OnePoint ℂ, OnePoint.fubiniStudyForm)` ($n = 1$, Monge–Ampère `γ = 1`,
`p = 1/2`, `q = 2`): for every `α > 0` there is `K > 0` with unbounded `∫ exp(α (-φ)^2) ω_FS`. -/
theorem theorem1_alpha_must_depend_on_entropy :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    let hωFS : OnePoint.fubiniStudyForm.IsKahler ℂ := OnePoint.isKahler_fubiniStudyForm
    let hn : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    let Γ : Set (Fin 1 → ℝ) := GardingCone 1 1
    let f : (Fin 1 → ℝ) → ℝ := fun lam ↦ (∏ j : Fin 1, lam j) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))
    let γ : ℝ := ((1 : ℕ) : ℝ)⁻¹ ^ (1 : ℕ)
    ∀ {α : ℝ}, 0 < α → ∃ K : ℝ, 0 < K ∧ ∀ CT : ℝ, 0 < CT → ∃ (φ F : OnePoint ℂ → ℝ),
      IsAdmissibleConeOperator 1 Γ f γ ∧ Continuous F ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ ∧
      sSup (Set.range φ) = 0 ∧
      ∫ x : OnePoint ℂ, Real.exp ((1 : ℝ) * F x) ∂hωFS.kahlerVolMeasure =
        (hωFS.kahlerVolMeasure Set.univ).toReal ∧
      ∫ x : OnePoint ℂ, Real.exp ((1 : ℝ) * F x) * |F x| ^ ((1 : ℝ) / 2)
        ∂hωFS.kahlerVolMeasure ≤ K ∧
      (∀ x : OnePoint ℂ, relEigenvalues hωFS hn x
        (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ x u w) ∈ Γ) ∧
      (∀ x : OnePoint ℂ, f (relEigenvalues hωFS hn x
        (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ x u w)) =
          (1 : ℝ) * Real.exp (F x)) ∧
      CT < ∫ x : OnePoint ℂ, Real.exp (α * (-φ x) ^ (2 : ℝ)) ∂hωFS.kahlerVolMeasure := by
  intro _ _ hωFS hn Γ f γ α hα
  let V : ℝ := (hωFS.kahlerVolMeasure Set.univ).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hωFS.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  obtain ⟨c_vol, hc_vol, hball_vol⟩ := exists_ball_measure_lower_bound
  let K₀ : ℝ := max 1 (4 * Real.pi * Real.sqrt (2 / α))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := V * (2 * (Real.log 2) ^ ((1 : ℝ) / 2) + 2 * K₀)
  refine ⟨K, mul_pos hV_pos
    (by linarith [Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (1 / 2 : ℝ)]),
    fun CT hCT ↦ ?_⟩
  let ε : ℝ := min (1 / 4) (min (Real.exp (-(2 * K₀ ^ 2))) (Real.sqrt (2 * c_vol / CT)))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _; have hε_le1 : ε ≤ 1 := by linarith
  have hlog_ge : 4 * K₀ ^ 2 < Real.log (2 / ε ^ 2) := by
    have hsq : ε ^ 2 ≤ Real.exp (-(4 * K₀ ^ 2)) :=
      (pow_le_pow_left₀ hε_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have h2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (4 * K₀ ^ 2)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; rw [← Real.log_exp (4 * K₀ ^ 2)]
    exact Real.log_lt_log (Real.exp_pos _) ((lt_div_iff₀ (sq_pos_of_pos hε_pos)).mpr (by linarith))
  have hlog_pos : 0 < Real.log (2 / ε ^ 2) := lt_trans (by positivity) hlog_ge
  let m : ℝ := K₀ / Real.sqrt (Real.log (2 / ε ^ 2))
  have hm_pos : 0 < m := div_pos hK₀_pos (Real.sqrt_pos.mpr hlog_pos)
  have hm_le_half : m ≤ 1 / 2 := (div_le_iff₀ (Real.sqrt_pos.mpr hlog_pos)).mpr (by
    linarith [show 2 * K₀ ≤ Real.sqrt (Real.log (2 / ε ^ 2)) by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * K₀)]
      exact Real.sqrt_le_sqrt (by linarith)])
  have hm_le1 : m ≤ 1 := by linarith
  let φ := potential m ε; let F := fun x ↦ Real.log (density m ε x)
  have hF_cont : Continuous F :=
    (continuous_density m hε_pos).log fun x ↦ (density_pos hm_pos hm_le1 hε_pos x).ne'
  have hφ_c2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ := (contMDiff_potential m hε_pos).of_le (by simp)
  have hexpF (x : OnePoint ℂ) : Real.exp ((1 : ℝ) * F x) = density m ε x := by
    rw [one_mul, Real.exp_log (density_pos hm_pos hm_le1 hε_pos x)]
  have heig (x : OnePoint ℂ) : relEigenvalues hωFS hn x
      (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ x)
      (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ x u w) = fun _ ↦ density m ε x := by
    have hform := c2PerturbedFormAt_potential m hε_pos x
    have hA : ∀ u w : TangentSpace 𝓘(ℝ, ℂ) x, (density m ε x • OnePoint.fubiniStudyForm.1 x)
        ![SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x u,
          SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x w] =
        (density m ε x • OnePoint.fubiniStudyForm.1 x) ![u, w] := by
      rw [← hform]; exact fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ x u w
    exact (relEigenvalues_congr hωFS hn x _ hA hform).trans
      (relEigenvalues_smul_fubiniStudy x (density m ε x) hA)
  refine ⟨φ, F, mongeAmpere_isAdmissibleConeOperator Nat.zero_lt_one, hF_cont, hφ_c2, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have hφ_np : ∀ x : OnePoint ℂ, φ x ≤ 0 := by
      intro x; induction x using OnePoint.rec with
      | infty => simp [φ, potential]
      | coe z =>
        dsimp only [φ, potential]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith)))
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hφ_np x))
      (le_csSup ⟨0, by rintro _ ⟨x, rfl⟩; exact hφ_np x⟩ ⟨OnePoint.infty, rfl⟩)
  · simpa only [hexpF] using integral_density_eq_totalVol hm_pos hm_le1 hε_pos
  · have hpt (x : OnePoint ℂ) : Real.exp ((1 : ℝ) * F x) * |F x| ^ ((1 : ℝ) / 2) ≤
        2 * (Real.log 2) ^ ((1 : ℝ) / 2) +
          2 * m * (Real.log (2 / ε ^ 2)) ^ ((1 : ℝ) / 2) * density 1 ε x := by
      rw [hexpF x]; have hd1_pos := density_pos zero_lt_one le_rfl hε_pos x
      have hlow : -Real.log 2 ≤ F x := by
        simpa [one_div, Real.log_inv] using Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
          (show 1 / 2 ≤ density m ε x by rw [density_eq_convex]; linarith [mul_pos hm_pos hd1_pos])
      have ht2 : 0 ≤ 2 * m * (Real.log (2 / ε ^ 2)) ^ ((1 : ℝ) / 2) * density 1 ε x :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hlog_pos.le _)) hd1_pos.le
      rcases le_or_gt (density m ε x) 2 with hle2 | hgt2
      · linarith [mul_le_mul hle2 (Real.rpow_le_rpow (abs_nonneg _)
          (abs_le.mpr ⟨hlow, Real.log_le_log (density_pos hm_pos hm_le1 hε_pos x) hle2⟩)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)) (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)]
      · have hdom : density m ε x ≤ 2 * m * density 1 ε x := by linarith [density_eq_convex m ε x]
        have hdens_le : density m ε x ≤ 2 / ε ^ 2 := by
          rw [density_eq_convex]
          have h1 := mul_le_mul_of_nonneg_left (density_one_le hε_pos hε_le1 x) hm_pos.le
          have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε_pos)).mpr (by nlinarith)
          nlinarith [show (2 : ℝ) / ε ^ 2 = 1 / ε ^ 2 + 1 / ε ^ 2 by ring]
        have hlog2_le : Real.log 2 ≤ Real.log (2 / ε ^ 2) :=
          Real.log_le_log (by norm_num) ((le_div_iff₀ (sq_pos_of_pos hε_pos)).mpr (by nlinarith))
        have hmul := mul_le_mul hdom (Real.rpow_le_rpow (abs_nonneg _)
          (abs_le.mpr ⟨by linarith, Real.log_le_log (density_pos hm_pos hm_le1 hε_pos x) hdens_le⟩)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)) (Real.rpow_nonneg (abs_nonneg _) _)
          (mul_nonneg (by positivity) hd1_pos.le)
        linarith [Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (1 / 2 : ℝ),
          show (2 * m * density 1 ε x) * (Real.log (2 / ε ^ 2)) ^ ((1 : ℝ) / 2) =
            2 * m * (Real.log (2 / ε ^ 2)) ^ ((1 : ℝ) / 2) * density 1 ε x by ring]
    have hint_lhs : Integrable (fun x : OnePoint ℂ ↦
        Real.exp ((1 : ℝ) * F x) * |F x| ^ ((1 : ℝ) / 2)) hωFS.kahlerVolMeasure :=
      continuous_integrable ((Real.continuous_exp.comp (continuous_const.mul hF_cont)).mul
        ((continuous_abs.comp hF_cont).rpow_const fun _ ↦ Or.inr (by norm_num)))
    have hint_d1 := continuous_integrable (μ := hωFS.kahlerVolMeasure) (continuous_density 1 hε_pos)
    exact (integral_mono hint_lhs ((integrable_const _).add (hint_d1.const_mul _)) hpt).trans_eq (by
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) (hint_d1.const_mul _), integral_const,
        integral_const_mul, smul_eq_mul, Measure.real,
        integral_density_eq_totalVol zero_lt_one le_rfl hε_pos]
      have hm_prod : m * (Real.log (2 / ε ^ 2)) ^ ((1 : ℝ) / 2) = K₀ := by
        dsimp only [m]; rw [← Real.sqrt_eq_rpow, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlog_pos).ne']
      dsimp only [V, K]; linear_combination 2 * V * hm_prod)
  · intro x; rw [heig x, mem_gardingCone_self_iff]; exact fun _ ↦ density_pos hm_pos hm_le1 hε_pos x
  · intro x; rw [heig x]; dsimp only [f]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Nat.cast_one,
      div_one, Real.rpow_one, one_mul, F, Real.exp_log (density_pos hm_pos hm_le1 hε_pos x)]
  · let Bε : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) ε
    have hlower : ∀ x ∈ Bε, 4 / ε ^ 4 ≤ Real.exp (α * (-φ x) ^ (2 : ℝ)) := by
      rintro _ ⟨z, hz, rfl⟩; have hz_lt : ‖z‖ < ε := by simpa [Metric.mem_ball] using hz
      have hlog1 : Real.log (1 / (2 * ε ^ 2)) ≤ -Real.log ((‖z‖ ^ 2 + ε ^ 2) / (1 + ‖z‖ ^ 2)) := by
        rw [one_div, Real.log_inv, neg_le_neg_iff]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr
          (by nlinarith [sq_nonneg ‖z‖, pow_le_pow_left₀ (norm_nonneg z) hz_lt.le 2]))
      have hlog2 : (1 / 2) * Real.log (2 / ε ^ 2) ≤ Real.log (1 / (2 * ε ^ 2)) := by
        have h8 : 8 * ε ^ 2 ≤ 1 := by nlinarith
        have hl := Real.log_le_log (by positivity) (show 2 / ε ^ 2 ≤ (1 / (2 * ε ^ 2)) ^ 2 by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hε_pos])
        rw [Real.log_pow] at hl; push_cast at hl; linarith
      have hnegφ : (K₀ / (4 * Real.pi)) * Real.sqrt (Real.log (2 / ε ^ 2)) ≤
          -φ (z : OnePoint ℂ) := by
        have h1 : (m / (2 * Real.pi)) * ((1 / 2) * Real.log (2 / ε ^ 2)) ≤
            -φ (z : OnePoint ℂ) := by
          dsimp only [φ, potential]; rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (hlog2.trans hlog1) (by positivity)
        have h2 : (m / (2 * Real.pi)) * ((1 / 2) * Real.log (2 / ε ^ 2)) =
            (K₀ / (4 * Real.pi)) * Real.sqrt (Real.log (2 / ε ^ 2)) := by
          dsimp only [m]; field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hlog_pos).ne']
          linarith [Real.mul_self_sqrt hlog_pos.le]
        linarith
      have hK₀_sq : 2 ≤ α * (K₀ / (4 * Real.pi)) ^ 2 := by
        have hge : 4 * Real.pi * Real.sqrt (2 / α) ≤ K₀ := le_max_right _ _
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          ((le_div_iff₀ (by positivity)).mpr (by linarith) : Real.sqrt (2 / α) ≤ K₀ / (4 * Real.pi))
          2
        rw [Real.sq_sqrt (by positivity)] at hsq
        simpa [mul_div_cancel₀ _ hα.ne'] using mul_le_mul_of_nonneg_left hsq hα.le
      refine (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr ?_)
      rw [Real.rpow_two, show (4 / ε ^ 4 : ℝ) = (2 / ε ^ 2) ^ 2 by ring, Real.log_pow]; push_cast
      have hsq_φ : (K₀ / (4 * Real.pi)) ^ 2 * Real.log (2 / ε ^ 2) ≤ (-φ (z : OnePoint ℂ)) ^ 2 := by
        rw [← Real.sq_sqrt hlog_pos.le, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnegφ 2
      exact (mul_le_mul_of_nonneg_right hK₀_sq hlog_pos.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_φ hα.le)
    have hint_exp : Integrable (fun x : OnePoint ℂ ↦ Real.exp (α * (-φ x) ^ (2 : ℝ)))
        hωFS.kahlerVolMeasure :=
      continuous_integrable (Real.continuous_exp.comp (continuous_const.mul
        ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr (by norm_num))))
    calc CT < (c_vol * ε ^ 2) * (4 / ε ^ 4) := by
          have hε_sq : ε ^ 2 ≤ 2 * c_vol / CT :=
            (pow_le_pow_left₀ hε_pos.le ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq
              (Real.sq_sqrt (by positivity))
          rw [show (c_vol * ε ^ 2) * (4 / ε ^ 4) = 4 * c_vol / ε ^ 2 by field_simp [hε_pos.ne'],
            lt_div_iff₀ (sq_pos_of_pos hε_pos)]
          linarith [show CT * ε ^ 2 ≤ 2 * c_vol by
            simpa [mul_div_cancel₀ _ hCT.ne'] using mul_le_mul_of_nonneg_left hε_sq hCT.le]
      _ ≤ (hωFS.kahlerVolMeasure Bε).toReal * (4 / ε ^ 4) :=
          mul_le_mul_of_nonneg_right (hball_vol ε hε_pos hε_le1) (by positivity)
      _ = ∫ _ in Bε, (4 / ε ^ 4) ∂hωFS.kahlerVolMeasure := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ x in Bε, Real.exp (α * (-φ x) ^ (2 : ℝ)) ∂hωFS.kahlerVolMeasure :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_exp.integrableOn
            (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).measurableSet hlower
      _ ≤ ∫ x : OnePoint ℂ, Real.exp (α * (-φ x) ^ (2 : ℝ)) ∂hωFS.kahlerVolMeasure :=
          setIntegral_le_integral hint_exp (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

/-- Direct negation of an entropy-independent Trudinger exponent on `(OnePoint ℂ, ω_FS)`. -/
theorem theorem1_no_entropy_independent_alpha :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    let hωFS : OnePoint.fubiniStudyForm.IsKahler ℂ := OnePoint.isKahler_fubiniStudyForm
    let hn : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    let Γ : Set (Fin 1 → ℝ) := GardingCone 1 1
    let f : (Fin 1 → ℝ) → ℝ := fun lam ↦ (∏ j : Fin 1, lam j) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))
    let γ : ℝ := ((1 : ℕ) : ℝ)⁻¹ ^ (1 : ℕ)
    ¬ ∃ α : ℝ, 0 < α ∧ ∀ K : ℝ, 0 < K → ∃ CT : ℝ, 0 < CT ∧ ∀ (φ F : OnePoint ℂ → ℝ),
      IsAdmissibleConeOperator 1 Γ f γ → Continuous F → ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ →
      sSup (Set.range φ) = 0 →
      ∫ x : OnePoint ℂ, Real.exp ((1 : ℝ) * F x) ∂hωFS.kahlerVolMeasure =
        (hωFS.kahlerVolMeasure Set.univ).toReal →
      ∫ x : OnePoint ℂ, Real.exp ((1 : ℝ) * F x) * |F x| ^ ((1 : ℝ) / 2)
        ∂hωFS.kahlerVolMeasure ≤ K →
      (∀ x : OnePoint ℂ, relEigenvalues hωFS hn x
        (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ x u w) ∈ Γ) →
      (∀ x : OnePoint ℂ, f (relEigenvalues hωFS hn x
        (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ x u w)) =
          (1 : ℝ) * Real.exp (F x)) →
      ∫ x : OnePoint ℂ, Real.exp (α * (-φ x) ^ (2 : ℝ)) ∂hωFS.kahlerVolMeasure ≤ CT := by
  intro _ _ hωFS hn Γ f γ; rintro ⟨α, hα, hbound⟩
  obtain ⟨K, hK, hfail⟩ := theorem1_alpha_must_depend_on_entropy hα
  obtain ⟨CT, hCT, hle⟩ := hbound K hK
  obtain ⟨φ, F, hOp, hF, hφ, hsup, hvol, hent, hlam, heq, hgt⟩ := hfail CT hCT
  exact not_le_of_gt hgt (hle φ F hOp hF hφ hsup hvol hent hlam heq)

end Papers.arxiv_2207_08983
end
