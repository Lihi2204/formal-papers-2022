module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.GaussianRBF1D
public import Papers.arxiv_2210_00462.GaussianWitnesses

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2210_00462.PopulationCalculus
import Papers.arxiv_2210_00462.RKHSBounds
import Papers.arxiv_2210_00462.TruncatedSteinIBP

/-!
# Source Erratum Counterexample for Truncated Integration by Parts (`\label{eq:termthreemore}`)

Compiling 1D Gaussian counterexample refuting the reversed-sign integrand
$+\langle \nabla V(x), g_n(x)\rangle$ printed in `\label{eq:termthreemore}`
(`iclr2023_conference.tex:739-751`) of *Improved Stein Variational Gradient Descent with Importance
Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik), proved under standard Lean axioms.

## Main declarations

* `errata_termthreemore_plus_gradV`: compiling counterexample at $\beta = -1/2$,
  $\rho = \mathcal{N}(10, 1)$, $\pi = \mathcal{N}(0, 1)$, $M = e^{25}$, $C_5 = 5 e^{25}$, showing
  all standing assumptions of Proposition 1 hold with $-( \beta + 1 ) (I_S - \delta) \le 0$ and
  $-(\beta + 1) I_M \le 0$, whereas the printed wrong-sign integral exceeds `20`.

## Source correspondence

* `iclr2023_conference.tex:739-752` (`\label{eq:termthreemore}`): sign counterexample on term $III$.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-! ### 1D Half-Line Gaussian Integrals and Sign Counterexample -/

section TermThreeErratum

private lemma integral_Iic_zero_exp_neg_three_fourths :
    ∫ u in Iic (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * u ^ 2) =
      Real.sqrt (Real.pi / (3 / 4 : ℝ)) / 2 := by
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-(3 / 4 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hsplit : ∫ u : ℝ, Real.exp (-(3 / 4 : ℝ) * u ^ 2) =
      (∫ u in Iic (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * u ^ 2)) +
        ∫ u in Ioi (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * u ^ 2) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  rw [integral_gaussian (3 / 4 : ℝ), integral_gaussian_Ioi (3 / 4 : ℝ)] at hsplit
  linarith

private lemma integrable_mul_exp_neg_three_fourths :
    Integrable (fun u : ℝ ↦ u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) := by
  have hbase : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hbase.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  have hsq : 0 ≤ (|u| - 2) ^ 2 := sq_nonneg _
  have hpoly : |u| ≤ 1 + u ^ 2 / 4 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith
  have hmul : |u| * Real.exp (-u ^ 2 / 4) ≤ 1 := by
    have hexp : 1 + u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (u ^ 2 / 4)]
    have h1 := mul_le_mul_of_nonneg_right (hpoly.trans hexp) (Real.exp_pos (-u ^ 2 / 4)).le
    rw [← Real.exp_add, show u ^ 2 / 4 + (-u ^ 2 / 4) = 0 by ring, Real.exp_zero] at h1
    exact h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -(3 / 4 : ℝ) * u ^ 2 = -u ^ 2 / 4 + -(1 / 2 : ℝ) * u ^ 2 by ring, Real.exp_add,
    ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hmul

private lemma integral_Iic_zero_mul_exp_neg_three_fourths :
    ∫ u in Iic (0 : ℝ), u * Real.exp (-(3 / 4 : ℝ) * u ^ 2) = -(2 / 3 : ℝ) := by
  let F : ℝ → ℝ := fun u ↦ -(2 / 3 : ℝ) * Real.exp (-(3 / 4 : ℝ) * u ^ 2)
  have hderiv : ∀ u : ℝ, HasDerivAt F (u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) u := fun u ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ -(3 / 4 : ℝ) * s ^ 2) (-(3 / 2 : ℝ) * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (-(3 / 4 : ℝ))).congr_deriv (by ring)
    exact (hd.exp.const_mul (-(2 / 3 : ℝ))).congr_deriv (by ring)
  have hcont : Continuous (fun u : ℝ ↦ u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) := by fun_prop
  have hint_lim : Tendsto (fun a : ℝ ↦ ∫ u in a..0, u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) atBot
      (𝓝 (∫ u in Iic (0 : ℝ), u * Real.exp (-(3 / 4 : ℝ) * u ^ 2))) :=
    intervalIntegral_tendsto_integral_Iic 0
      integrable_mul_exp_neg_three_fourths.integrableOn tendsto_id
  have hexp_lim : Tendsto F atBot (𝓝 0) := by
    have hnorm : Tendsto (fun a : ℝ ↦ Real.exp (-(3 / 4 : ℝ) * a ^ 2)) atBot (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Real.tendsto_exp_atBot
        (Eventually.of_forall fun a ↦ (Real.exp_pos _).le) ?_
      filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
      rw [Real.exp_le_exp]
      nlinarith
    simpa [F] using hnorm.const_mul (-(2 / 3 : ℝ))
  have hftc_lim : Tendsto (fun a : ℝ ↦ ∫ u in a..0, u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) atBot
      (𝓝 (-(2 / 3 : ℝ))) := by
    have hsub : Tendsto (fun a : ℝ ↦ F 0 - F a) atBot (𝓝 (F 0 - 0)) :=
      tendsto_const_nhds.sub hexp_lim
    rw [show F 0 - 0 = -(2 / 3 : ℝ) by dsimp [F]; norm_num] at hsub
    refine hsub.congr fun a ↦ ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (hcont.intervalIntegrable a 0)]
  exact tendsto_nhds_unique hint_lim hftc_lim

private lemma sqrt_div_three_fourths_eq :
    Real.sqrt (Real.pi / (3 / 4 : ℝ)) = 2 * Real.sqrt Real.pi / Real.sqrt 3 := by
  rw [show Real.pi / (3 / 4 : ℝ) = (4 * Real.pi) / 3 by ring, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma termthreemore_half_trunc_bound :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := E1) (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace E1 ℝ := hk.rkhs
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace)
      (gaussian1D 10 1 one_pos) stdGaussian1D
    let I_M := ∫ x, ∫ y, (gaussian1D 10 1 one_pos x / stdGaussian1D x) ^ (-1 / 2 : ℝ) *
      min ((stdGaussian1D x / gaussian1D 10 1 one_pos x) ^ (-1 / 2 : ℝ)) (Real.exp 25) *
      steinIntegrand (rkhsKernel hk.KolmogorovSpace) (gaussian1D 10 1 one_pos) stdGaussian1D x y
      ∂(densityMeasure (gaussian1D 10 1 one_pos)) ∂(densityMeasure (gaussian1D 10 1 one_pos))
    0 < I_S - I_M ∧ 2 * (I_S - I_M) ≤ I_S := by
  intro hk _ I_S I_M
  let ρ := gaussian1D 10 1 one_pos
  let π := stdGaussian1D
  let β : ℝ := -1 / 2
  let M : ℝ := Real.exp 25
  have hρ := isSmoothProbDensity_gaussian1D 10 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hM_pos : 0 < M := Real.exp_pos 25
  have hI_eq : I_S = 100 / Real.sqrt 3 := by
    simpa [I_S] using (steinFisherInfo_gaussian1D 10).trans (by norm_num)
  have ht11 : M * (ρ (lineToEuc1D 11) / π (lineToEuc1D 11)) ^ β < 1 := by
    dsimp [M, β, ρ, π]
    rw [gaussian1D_div_stdGaussian1D, lineToEuc1D_apply, ← Real.exp_mul, ← Real.exp_add,
      Real.exp_lt_one_iff]
    norm_num
  obtain ⟨-, -, hgap_pos, hIS_int, hgap_eq, -⟩ :=
    truncation_gap_1d_properties 10 β M hM_pos (by norm_num) 11 ht11
  have hgap_int := gap_integrable_gaussian1D 10 β M hM_pos.le
  let c_cap : ℝ → ℝ := fun t ↦ max 0 (1 - M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β)
  have hc_zero : ∀ t : ℝ, t ≤ 10 → c_cap t = 0 := fun t ht ↦ by
    have hge1 : 1 ≤ M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β := by
      dsimp [M, β, ρ, π]
      rw [gaussian1D_div_stdGaussian1D, lineToEuc1D_apply, ← Real.exp_mul, ← Real.exp_add,
        Real.one_le_exp_iff]
      linarith
    exact max_eq_left (by linarith)
  have hI_S_half : ∫ t in Ioi (10 : ℝ),
      ((10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) * ρ (lineToEuc1D t)) = I_S / 2 := by
    have hpt : ∀ t : ℝ,
        (10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) * ρ (lineToEuc1D t) =
          (100 / (Real.sqrt 2 * Real.sqrt (2 * Real.pi))) *
            Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) := fun t ↦ by
      dsimp [ρ]; rw [gaussian1D_eq, lineToEuc1D_apply]; simp_rw [mul_one]
      have he : Real.exp (-(t - 10) ^ 2 / 4) * Real.exp (-((t - 10) ^ 2) / 2) =
          Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 10 ^ 2 / Real.sqrt 2 * Real.exp (-(t - 10) ^ 2 / 4) *
            (1 / Real.sqrt (2 * Real.pi) * Real.exp (-((t - 10) ^ 2) / 2))
          = (100 / (Real.sqrt 2 * Real.sqrt (2 * Real.pi))) *
              (Real.exp (-(t - 10) ^ 2 / 4) * Real.exp (-((t - 10) ^ 2) / 2)) := by ring
        _ = _ := by rw [he]
    simp_rw [hpt, integral_const_mul]
    have hshift : ∫ t in Ioi (10 : ℝ), Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * u ^ 2) := by
      have h1 : ∫ u : ℝ, (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-(3 / 4 : ℝ) * u ^ 2)) u =
          ∫ u in Ioi (0 : ℝ), Real.exp (-(3 / 4 : ℝ) * u ^ 2) :=
        integral_indicator measurableSet_Ioi
      have h2 : ∫ t : ℝ,
          (Ioi (10 : ℝ)).indicator (fun t ↦ Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2)) t =
          ∫ t in Ioi (10 : ℝ), Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) :=
        integral_indicator measurableSet_Ioi
      rw [← h2, ← h1, ← integral_sub_right_eq_self
        (Set.indicator (Ioi (0 : ℝ)) fun u ↦ Real.exp (-(3 / 4 : ℝ) * u ^ 2)) 10]
      congr 1; ext t; by_cases ht : 10 < t <;> simp [ht, sub_pos]
    rw [hshift, integral_gaussian_Ioi (3 / 4 : ℝ), hI_eq, Real.sqrt_mul (by norm_num),
      sqrt_div_three_fourths_eq]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi_ne, h2_ne, h3_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have htrunc_half : I_S - I_M ≤ I_S / 2 := by
    rw [hgap_eq, integral_euc1_eq]
    simp_rw [lineToEuc1D_apply]
    change ∫ t, c_cap t * ((10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) *
        ρ (lineToEuc1D t)) ≤ I_S / 2
    have h1_int : Integrable (fun t ↦ c_cap t * ((10 ^ 2 / Real.sqrt 2) *
        Real.exp (-(t - 10) ^ 2 / 4) * ρ (lineToEuc1D t))) := by
      have h := (integrable_euc1_iff _).1 hgap_int
      simp_rw [lineToEuc1D_apply] at h
      exact h
    have h2_int : Integrable (fun t ↦ (10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) *
        ρ (lineToEuc1D t)) := by
      have h := (integrable_euc1_iff _).1 hIS_int
      simp_rw [lineToEuc1D_apply] at h
      exact h
    have hsplit : ∫ t, c_cap t * ((10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) *
          ρ (lineToEuc1D t)) =
        ∫ t in Ioi (10 : ℝ), c_cap t * ((10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) *
          ρ (lineToEuc1D t)) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (10 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          h1_int.integrableOn h1_int.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          simp [hc_zero t (mem_Iic.1 ht)], zero_add]
    have hmono : ∫ t in Ioi (10 : ℝ), c_cap t * ((10 ^ 2 / Real.sqrt 2) *
          Real.exp (-(t - 10) ^ 2 / 4) * ρ (lineToEuc1D t)) ≤
        ∫ t in Ioi (10 : ℝ), ((10 ^ 2 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) *
          ρ (lineToEuc1D t)) := by
      refine setIntegral_mono_on h1_int.integrableOn h2_int.integrableOn measurableSet_Ioi
        fun t _ ↦ ?_
      have hc1 : c_cap t ≤ 1 := max_le zero_le_one (by
        have : 0 ≤ M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β :=
          mul_nonneg hM_pos.le (Real.rpow_nonneg (div_pos (hρ.pos _) (hπ.pos _)).le _)
        linarith)
      exact mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hρ.pos _).le) hc1
    exact (hsplit.symm ▸ hmono).trans_eq hI_S_half
  exact ⟨hgap_pos, by linarith⟩

private lemma termthreemore_J_lower_bound :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := E1) (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace E1 ℝ := hk.rkhs
    let ρ := gaussian1D 10 1 one_pos
    let g := popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ stdGaussian1D
      (-1 / 2 : ℝ) (Real.exp 25)
    Integrable (fun x ↦ (ρ x / stdGaussian1D x) ^ (-1 / 2 : ℝ) *
        ⟪gradient potentialQuad1D x, g x⟫_ℝ) (densityMeasure ρ) ∧
      50 / Real.sqrt 3 - 10 / (3 * Real.sqrt Real.pi) ≤
        ∫ x, (ρ x / stdGaussian1D x) ^ (-1 / 2 : ℝ) *
          ⟪gradient potentialQuad1D x, g x⟫_ℝ ∂(densityMeasure ρ) := by
  intro hk _ ρ g
  let π := stdGaussian1D
  let β : ℝ := -1 / 2
  let M : ℝ := Real.exp 25
  have hρ := isSmoothProbDensity_gaussian1D 10 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hH := isKernelBoundedDeriv_rbf_half
  have hlog := integrable_logRatioGrad_gaussian1D 10
  have hint_wV := integrable_rpow_ratio_mul_norm_grad_potentialQuad1D 10 β
  have hM_pos : 0 < M := Real.exp_pos 25
  have hw : HasTruncatedWeightGradBound ρ π β M (5 * Real.exp 25) := by
    convert hasTruncatedWeightGradBound_gaussian1D 10 β M hM_pos using 1
    dsimp [β, M]; norm_num
  let J_integrand : E1 → ℝ := fun x ↦ (ρ x / π x) ^ β * ⟪gradient potentialQuad1D x, g x⟫_ℝ
  have hJ_int : Integrable J_integrand (densityMeasure ρ) := by
    rw [integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)]
    let Mg : ℝ := M * 1 * Real.sqrt (steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π)
    have hg_bd : ∀ x, ‖g x‖ ≤ Mg := norm_popLimitVecField_le hρ hπ hH hlog hM_pos
    refine (hint_wV.const_mul Mg).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have hg_cont : Continuous g :=
        (lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM_pos).continuous
      have hV_cont : Continuous (gradient potentialQuad1D) := by
        rw [show gradient potentialQuad1D = id from funext gradient_potentialQuad1D]
        exact continuous_id
      exact (hρ.continuous.measurable.mul (((hρ.measurable.div hπ.measurable).pow_const β).mul
        (hV_cont.inner hg_cont).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (hρ.pos x),
        abs_of_pos (Real.rpow_pos_of_pos (div_pos (hρ.pos x) (hπ.pos x)) _)]
      calc ρ x * ((ρ x / π x) ^ β * |⟪gradient potentialQuad1D x, g x⟫_ℝ|)
          ≤ ρ x * ((ρ x / π x) ^ β * (‖gradient potentialQuad1D x‖ * Mg)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
              (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _)) (hρ.pos x).le
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hg_bd x) (norm_nonneg _))
        _ = Mg * ((ρ x / π x) ^ β * ρ x * ‖gradient potentialQuad1D x‖) := by ring
  let J1d : ℝ → ℝ := fun t ↦ (min 1 (M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β)) *
    (t * (10 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) * ρ (lineToEuc1D t))
  have hJ_pt : ∀ t : ℝ,
      ρ (lineToEuc1D t) • J_integrand (lineToEuc1D t) = J1d t := fun t ↦ by
    dsimp [J1d, J_integrand, g]
    have he0 : ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0,
        EuclideanSpace.basisFun (Fin 1) ℝ 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, one_pow]
    have hx_e0 : lineToEuc1D t = t • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
      ext i; fin_cases i; simp [EuclideanSpace.basisFun_apply]
    have hinner_t :
        ⟪lineToEuc1D t,
          ((10 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4)) •
            EuclideanSpace.basisFun (Fin 1) ℝ 0⟫_ℝ =
          t * ((10 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4)) := by
      rw [hx_e0, real_inner_smul_left, real_inner_smul_right, he0, mul_one]
    rw [popLimitVecField_def, kernelizedWassersteinGrad_gaussian1D,
      gradient_potentialQuad1D, lineToEuc1D_apply, real_inner_smul_right, hinner_t]
    have hrp : 0 < (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β :=
      Real.rpow_pos_of_pos (div_pos (hρ.pos _) (hπ.pos _)) _
    have hinv : (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β *
        (π (lineToEuc1D t) / ρ (lineToEuc1D t)) ^ β = 1 := by
      rw [← Real.mul_rpow (div_pos (hρ.pos _) (hπ.pos _)).le
        (div_pos (hπ.pos _) (hρ.pos _)).le,
        div_mul_div_cancel₀ (hπ.pos _).ne', div_self (hρ.pos _).ne', Real.one_rpow]
    have hmin : (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β *
        min ((π (lineToEuc1D t) / ρ (lineToEuc1D t)) ^ β) M =
        min 1 (M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β) := by
      rw [mul_min_of_nonneg _ _ hrp.le, hinv, mul_comm _ M]
    linear_combination ((t * (10 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4)) *
      ρ (lineToEuc1D t)) * hmin
  have hJ1d_int : Integrable J1d := by
    have h1 := (integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)).1 hJ_int
    rw [integrable_euc1_iff] at h1
    exact h1.congr (ae_of_all _ hJ_pt)
  have hJ_val : ∫ x, J_integrand x ∂(densityMeasure ρ) = ∫ t : ℝ, J1d t := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le), integral_euc1_eq]
    exact integral_congr_ae (ae_of_all _ hJ_pt)
  have hJ_split : ∫ t : ℝ, J1d t = (∫ t in Iic (10 : ℝ), J1d t) + ∫ t in Ioi (10 : ℝ), J1d t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hJ1d_int.integrableOn
      hJ1d_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hJ_pos_gt : 0 ≤ ∫ t in Ioi (10 : ℝ), J1d t := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht10 : 10 < t := mem_Ioi.1 ht
    have hm_nn : 0 ≤ min 1 (M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β) :=
      le_min zero_le_one (mul_nonneg hM_pos.le
        (Real.rpow_nonneg (div_pos (hρ.pos _) (hπ.pos _)).le _))
    exact mul_nonneg hm_nn (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (Real.exp_pos _).le) (hρ.pos _).le)
  have hIic_eq :
      ∫ t in Iic (10 : ℝ), J1d t = 50 / Real.sqrt 3 - 10 / (3 * Real.sqrt Real.pi) := by
    have hpt : ∀ t ∈ Iic (10 : ℝ), J1d t =
        (10 / (Real.sqrt 2 * Real.sqrt (2 * Real.pi))) *
          (10 * Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) +
            (t - 10) * Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2)) := fun t ht ↦ by
      have ht10 : t ≤ 10 := mem_Iic.1 ht
      have hmin1 : min 1 (M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β) = 1 := by
        refine min_eq_left ?_
        dsimp [M, β, ρ, π]
        rw [gaussian1D_div_stdGaussian1D, lineToEuc1D_apply, ← Real.exp_mul, ← Real.exp_add,
          Real.one_le_exp_iff]
        linarith
      dsimp [J1d]; rw [hmin1, one_mul]; dsimp [ρ]
      rw [gaussian1D_eq, lineToEuc1D_apply]; simp_rw [mul_one]
      have he : Real.exp (-(t - 10) ^ 2 / 4) * Real.exp (-((t - 10) ^ 2) / 2) =
          Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t * (10 / Real.sqrt 2) * Real.exp (-(t - 10) ^ 2 / 4) *
            (1 / Real.sqrt (2 * Real.pi) * Real.exp (-((t - 10) ^ 2) / 2))
          = (10 / (Real.sqrt 2 * Real.sqrt (2 * Real.pi))) *
              (t * (Real.exp (-(t - 10) ^ 2 / 4) * Real.exp (-((t - 10) ^ 2) / 2))) := by ring
        _ = _ := by rw [he]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hpt, integral_const_mul]
    have hshift : ∫ t in Iic (10 : ℝ), (10 * Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2) +
          (t - 10) * Real.exp (-(3 / 4 : ℝ) * (t - 10) ^ 2)) =
        ∫ u in Iic (0 : ℝ),
          (10 * Real.exp (-(3 / 4 : ℝ) * u ^ 2) + u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) := by
      let F : ℝ → ℝ := fun u ↦
        10 * Real.exp (-(3 / 4 : ℝ) * u ^ 2) + u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)
      have h1 : ∫ u : ℝ, (Iic (0 : ℝ)).indicator F u = ∫ u in Iic (0 : ℝ), F u :=
        integral_indicator measurableSet_Iic
      have h2 : ∫ t : ℝ, (Iic (10 : ℝ)).indicator (fun t ↦ F (t - 10)) t =
          ∫ t in Iic (10 : ℝ), F (t - 10) :=
        integral_indicator measurableSet_Iic
      rw [← h2, ← h1, ← integral_sub_right_eq_self (Set.indicator (Iic (0 : ℝ)) F) 10]
      congr 1; ext t; by_cases ht : t ≤ 10 <;> simp [ht, F]
    have hint_e : Integrable (fun u : ℝ ↦ 10 * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul 10
    have hint_u : Integrable (fun u : ℝ ↦ u * Real.exp (-(3 / 4 : ℝ) * u ^ 2)) :=
      integrable_mul_exp_neg_three_fourths
    rw [hshift, integral_add hint_e.integrableOn hint_u.integrableOn, integral_const_mul,
      integral_Iic_zero_exp_neg_three_fourths, integral_Iic_zero_mul_exp_neg_three_fourths,
      Real.sqrt_mul (by norm_num), sqrt_div_three_fourths_eq]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi_ne, h2_ne, h3_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact ⟨hJ_int, by rw [hJ_val, hJ_split]; linarith [hIic_eq, hJ_pos_gt]⟩

/-- **Errata counterexample (`iclr2023_conference.tex:739-751`, `\label{eq:termthreemore}`)**
refuting the wrong-sign integral $III = \int (\rho_n/\pi)^\beta (\langle \nabla V, g_n\rangle +
\mathrm{div}(g_n))\, d\rho_n$: at `β = -1/2`, `ρ = gaussian1D 10 1`, `π = stdGaussian1D`,
`potentialQuad1D x = (x 0)^2 / 2`, `M = Real.exp 25`, and `C5 = 5 * Real.exp 25`, all assumptions
of Proposition 1 hold with `0 < δ` and `2 * δ ≤ I_S`, yet `-(β + 1) * (I_S - δ) ≤ 0` and
`-(β + 1) * I_M ≤ 0`, whereas the printed wrong-sign integral exceeds `20`. -/
theorem errata_termthreemore_plus_gradV :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D 10 1 one_pos
    let π := stdGaussian1D
    let β : ℝ := -1 / 2
    let M : ℝ := Real.exp 25
    let C5 : ℝ := 5 * Real.exp 25
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π
    let I_M := ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
      steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ π x y
      ∂(densityMeasure ρ) ∂(densityMeasure ρ)
    let g := popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ π β M
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ I_S ∧
      IsPotentialLSmooth potentialQuad1D 1 ∧
      (∀ x, π x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-potentialQuad1D x)) ∧
      IsSmoothProbDensity ρ ∧ IsSmoothProbDensity π ∧
      IsKernelBoundedDeriv hk.KolmogorovSpace 1 ∧
      HasTruncationApprox (rkhsKernel hk.KolmogorovSpace) ρ π β δ M ∧
      HasTruncatedWeightGradBound ρ π β M C5 ∧
      Integrable (logRatioGrad ρ π) (densityMeasure ρ) ∧
      Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient potentialQuad1D x‖) ∧
      -(β + 1) * (I_S - δ) ≤ 0 ∧
      -(β + 1) * I_M ≤ 0 ∧
      20 < ∫ x, (ρ x / π x) ^ β * (⟪gradient potentialQuad1D x, g x⟫_ℝ + eucDiv g x)
        ∂(densityMeasure ρ) := by
  intro hk _ ρ π β M C5 I_S I_M g
  have hρ := isSmoothProbDensity_gaussian1D 10 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hH := isKernelBoundedDeriv_rbf_half
  have hlog := integrable_logRatioGrad_gaussian1D 10
  have hint_w := integrable_rpow_ratio_mul_gaussian1D 10 β
  have hint_wV := integrable_rpow_ratio_mul_norm_grad_potentialQuad1D 10 β
  have hM_pos : 0 < M := Real.exp_pos 25
  have hw : HasTruncatedWeightGradBound ρ π β M C5 := by
    convert hasTruncatedWeightGradBound_gaussian1D 10 β M hM_pos using 1
    dsimp [C5, β, M]; norm_num
  have hI_eq : I_S = 100 / Real.sqrt 3 := by
    simpa [I_S] using (steinFisherInfo_gaussian1D 10).trans (by norm_num)
  have hV_c1 : ContDiff ℝ 1 potentialQuad1D :=
    ((isPotentialLSmooth_def potentialQuad1D 1).mp isPotentialLSmooth_potentialQuad1D).2.1.of_le
      (by norm_num)
  have hibp := truncated_stein_ibp (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * Real.pi))
    hV_c1 stdGaussian1D_eq_potential hρ hπ hH hw hM_pos hlog hint_w hint_wV
  have ht11 : M * (ρ (lineToEuc1D 11) / π (lineToEuc1D 11)) ^ β < 1 := by
    dsimp [M, β, ρ, π]
    rw [gaussian1D_div_stdGaussian1D, lineToEuc1D_apply, ← Real.exp_mul, ← Real.exp_add,
      Real.exp_lt_one_iff]
    norm_num
  obtain ⟨hIM_nn, hIM_le_IS, -, -, -, htrunc⟩ :=
    truncation_gap_1d_properties 10 β M hM_pos (by norm_num) 11 ht11
  obtain ⟨htrunc_pos, htwo_δ⟩ := termthreemore_half_trunc_bound
  obtain ⟨hJ_int, hJ_lb⟩ := termthreemore_J_lower_bound
  change 0 ≤ I_M at hIM_nn
  change I_M ≤ I_S at hIM_le_IS
  change 0 < I_S - I_M at htrunc_pos
  change 2 * (I_S - I_M) ≤ I_S at htwo_δ
  have hibp_int : Integrable (fun x ↦ (ρ x / π x) ^ β * (-⟪gradient potentialQuad1D x, g x⟫_ℝ +
      eucDiv g x)) (densityMeasure ρ) := hibp.1
  have hibp_eq : ∫ x, (ρ x / π x) ^ β * (-⟪gradient potentialQuad1D x, g x⟫_ℝ + eucDiv g x)
      ∂(densityMeasure ρ) = -(β + 1) * I_M := hibp.2
  have hJ_int' : Integrable (fun x ↦ (ρ x / π x) ^ β * ⟪gradient potentialQuad1D x, g x⟫_ℝ)
      (densityMeasure ρ) := hJ_int
  have hJ_lb' : 50 / Real.sqrt 3 - 10 / (3 * Real.sqrt Real.pi) ≤
      ∫ x, (ρ x / π x) ^ β * ⟪gradient potentialQuad1D x, g x⟫_ℝ ∂(densityMeasure ρ) := hJ_lb
  let δ : ℝ := I_S - I_M
  refine ⟨δ, htrunc_pos, htwo_δ, isPotentialLSmooth_potentialQuad1D, stdGaussian1D_eq_potential,
    hρ, hπ, hH, htrunc, hw, hlog, hint_wV, ?_, ?_, ?_⟩
  · have hIS_sub : I_S - δ = I_M := by dsimp [δ]; ring
    rw [hIS_sub]
    have : 0 ≤ (β + 1) * I_M := by dsimp [β]; linarith [hIM_nn]
    linarith
  · have : 0 ≤ (β + 1) * I_M := by dsimp [β]; linarith [hIM_nn]
    linarith
  · have hsplit_int :
        (fun x ↦ (ρ x / π x) ^ β * (⟪gradient potentialQuad1D x, g x⟫_ℝ + eucDiv g x)) =
          fun x ↦ 2 * ((ρ x / π x) ^ β * ⟪gradient potentialQuad1D x, g x⟫_ℝ) +
            (ρ x / π x) ^ β * (-⟪gradient potentialQuad1D x, g x⟫_ℝ + eucDiv g x) :=
      funext fun x ↦ by ring
    rw [hsplit_int, integral_add (hJ_int'.const_mul 2) hibp_int, integral_const_mul, hibp_eq]
    have hsqrt3_lt : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h50 : (25 : ℝ) < 50 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    have hsqrtpi_gt : (5 / 3 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_three]
    have h20pi : 20 / (3 * Real.sqrt Real.pi) < 4 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h100_eq : (100 : ℝ) / Real.sqrt 3 = 2 * (50 / Real.sqrt 3) := by ring
    have h10pi_eq : 2 * (10 / (3 * Real.sqrt Real.pi)) = 20 / (3 * Real.sqrt Real.pi) := by ring
    have hIM_half : -(50 / Real.sqrt 3) ≤ -(β + 1) * I_M := by
      have hβ_half : β + 1 = 1 / 2 := by dsimp [β]; norm_num
      rw [hβ_half]
      have hIs_bd : I_M ≤ 2 * (50 / Real.sqrt 3) := (hIM_le_IS.trans_eq hI_eq).trans_eq h100_eq
      linarith
    linarith [hJ_lb', hsqrt3_lt, h50, h20pi, h10pi_eq, hIM_half]

end TermThreeErratum

end Papers.arxiv_2210_00462
