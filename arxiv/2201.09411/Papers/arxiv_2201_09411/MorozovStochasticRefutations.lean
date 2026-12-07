module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.MorozovDiscrepancy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2201_09411.MorozovLogarithmicRates
import Papers.arxiv_2201_09411.RegularizationRates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 2.3 Theorem 3: Literal Stochastic Disproofs

Formalizes five literal disproofs of Theorem 3 on `(greenOp, greenCovOp)`
from Section 2.3 of Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for linear
inverse problems* (`arXiv:2201.09411v1`, `ChenZhang.tex`), under
standard Lean axioms:

1. `not_literal_thmPosteriori_chi1_holder`: for every `p > 0`, `χ₁` with `f(s) = (1 + s)^(-p)`
   fails `O(δ ^ (4p / (2p + 1)))` MSE (noise decays as `O((log δ⁻¹)^(-2p))`).
2. `not_literal_thmPosteriori_chi1_concaveLog`: for every `μ > 0`, `χ₁` with logarithmic `f`
   fails `O((log δ⁻¹)^(-2μ))` MSE (`O((log log δ⁻¹)^(-2μ))`).
3. `not_literal_thmPosteriori_chi1_stoppingTime_log`: for every `μ, p > 0`, `t*₁` violates the
   literal `o(δ ^ (-2 / (2p + 1)) * (log δ⁻¹) ^ (-2 / (2p + 1)))` stopping-time claim.
4. `not_literal_thmPosteriori_chi2_holder`: for every `p > 0`, `χ₂` with `f(s) = (1 + s)^(-p)`
   overshoots (`t*₂ ≥ c₁ δ^(-1/p)`), refuting both the stopping-time and MSE bounds.
5. `not_literal_thmPosteriori_chi2_concaveLog`: for every `μ > 0`, `χ₂` with logarithmic `f`
   overshoots (`t*₂ ≥ exp(c₁ δ^(-1/μ))`), refuting both stopping-time bounds and the MSE rate.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

section GreenTheoremThreeRefutations

private lemma log_inv_ge_one_of_le_exp {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ Real.exp (-1)) :
    1 ≤ Real.log δ⁻¹ := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((inv_anti₀ hδ hle).trans_eq' (by rw [Real.exp_neg, inv_inv]))

private lemma log_le_inv_mul_rpow {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ r⁻¹ * x ^ r := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx] at h1
  exact (le_inv_mul_iff₀ hr).mpr (by linarith)

private lemma rpow_contra_of_le_gap {c C δ e gap : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hδ : 0 < δ) (hgap : 0 < gap) (hδ_le : δ ≤ (c / (2 * C)) ^ (1 / gap))
    (hle : c * δ ^ e ≤ C * δ ^ (e + gap)) : False := by
  have hδ_gap : δ ^ gap ≤ c / (2 * C) :=
    (Real.rpow_le_rpow hδ.le hδ_le hgap.le).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one]
  have hcomp : c * δ ^ e ≤ (c / 2) * δ ^ e := calc
    c * δ ^ e ≤ C * δ ^ (e + gap) := hle
    _ = C * δ ^ gap * δ ^ e := by rw [Real.rpow_add hδ]; ring
    _ ≤ C * (c / (2 * C)) * δ ^ e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_gap hC.le)
          (Real.rpow_nonneg hδ.le _)
    _ = (c / 2) * δ ^ e := by field_simp [hC.ne']
  linarith [le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos hδ e)]

private lemma greenOp_mode0_init_gt {yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure} {δ : ℝ}
    (hδ_lt : δ < 1 / (4 * Real.pi ^ 2)) (hyδ : ‖yδ‖ ≤ δ) :
    2 * δ < ‖greenOp (greenSineLp 0) - yδ‖ := by
  have h1 : ‖greenOp (greenSineLp 0)‖ = 1 / Real.pi ^ 2 := by
    simpa only [sub_zero, one_smul, abs_one] using greenOp_mode0_norm 1
  have h4 : 4 * δ < 1 / Real.pi ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)).mp hδ_lt]
  have htri := norm_add_le (greenOp (greenSineLp 0) - yδ) yδ
  rw [sub_add_cancel, h1] at htri
  linarith [norm_nonneg yδ]

private lemma hasSourceCondition_greenSineLp_zero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    0 < (φ ((greenSingularVal 0) ^ 2))⁻¹ ∧
      HasSourceCondition greenOp (greenSineLp 0) 0 φ (φ ((greenSingularVal 0) ^ 2))⁻¹ := by
  have hs0 : 0 < (greenSingularVal 0) ^ 2 := sq_pos_of_pos (greenSingularVal_pos 0)
  have hφ_pos : 0 < φ ((greenSingularVal 0) ^ 2) := hφ.pos hs0
  refine ⟨inv_pos.mpr hφ_pos, (hasSourceCondition_def _ _ _ _ _).mpr
    ⟨(φ ((greenSingularVal 0) ^ 2))⁻¹ • greenSineLp 0, ?_, ?_⟩⟩
  · rw [norm_smul, orthonormal_greenSineLp.1 0, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le)]
  · have h0 := cfc_gramOp_apply_u isSingularBasis_greenOp (continuous_indexZeroExt hφ) 0
    rw [coe_greenKerPerpBasis_apply, indexZeroExt_of_pos _ hs0] at h0
    rw [sub_zero, map_smul, h0, smul_smul, inv_mul_cancel₀ hφ_pos.ne', one_smul]

private lemma greenOp_mode0_chi1_mse_lb {f : ℝ → ℝ} (hf_bd : IsBoundedAuxFun f)
    (hf_nn : ∀ s ≥ 0, 0 ≤ f s) (hf_anti : AntitoneOn f (Set.Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ ≤ 1 / (4 * Real.pi ^ 2)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let tStar : ℝ≥0 := (stoppingTimeMean greenOp (greenSineLp 0) 0 2 δ).toNNReal
    2 * δ < ‖greenOp (greenSineLp 0) - 0‖ ∧
      (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2)) *
          (f (Real.pi ^ 4 * Real.log δ⁻¹)) ^ 2 ≤
        ∫ ω, ‖(sarMildSolutionL2 greenOp (greenSineLp 0) 0 hβ greenKerPerpBasis
          greenSingularVal greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P := by
  intro P hβ tStar
  have hinit : 2 * δ < ‖greenOp (greenSineLp 0) - 0‖ := by
    have hnorm : ‖greenOp (greenSineLp 0) - 0‖ = 1 / Real.pi ^ 2 := by
      simpa only [one_smul, abs_one] using greenOp_mode0_norm 1
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hδ_lt zero_le_two).trans_lt <|
      (by ring : 2 * (1 / (4 * Real.pi ^ 2)) = 1 / (2 * Real.pi ^ 2)) ▸
      one_div_lt_one_div_of_lt (sq_pos_of_pos Real.pi_pos) (by linarith [sq_pos_of_pos Real.pi_pos])
  obtain ⟨ht_pos, hroot, _⟩ := exists_unique_root_discrepancyMean (map_zero greenOp)
    (by norm_num : (1 : ℝ) < 2) hδ (by simpa only [sub_zero, norm_zero] using hδ.le) hinit
  set t₁ : ℝ := stoppingTimeMean greenOp (greenSineLp 0) 0 2 δ
  have ht_coe : (tStar : ℝ) = t₁ := Real.coe_toNNReal _ ht_pos.le
  have hexp2 : Real.exp (-2 * (greenSingularVal 0) ^ 2 * t₁) = 4 * Real.pi ^ 4 * δ ^ 2 := by
    have hnorm_eq : ‖greenOp (showalterMean greenOp (greenSineLp 0) 0 t₁) - 0‖ = 2 * δ := by
      rw [discrepancyMean_def] at hroot; exact eq_of_sub_eq_zero hroot
    have hsq0 := norm_greenOp_showalterMean_mode0_sq 1 t₁
    rw [one_smul, hnorm_eq, mul_pow] at hsq0
    have h1 : (1 / Real.pi ^ 2) ^ 2 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * t₁) =
        4 * δ ^ 2 := by linarith
    calc Real.exp (-2 * (greenSingularVal 0) ^ 2 * t₁)
        = (1 / Real.pi ^ 2) ^ 2 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * t₁) *
            Real.pi ^ 4 := by field_simp [Real.pi_ne_zero]
      _ = 4 * Real.pi ^ 4 * δ ^ 2 := by rw [h1]; ring
  have h1_half : 1 / 2 ≤ 1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (tStar : ℝ)) := by
    rw [ht_coe, hexp2]
    have h1 := pow_le_pow_left₀ hδ.le hδ_lt 2
    rw [show (1 / (4 * Real.pi ^ 2)) ^ 2 = 1 / (16 * Real.pi ^ 4) by ring] at h1
    have hsq1 : 4 * Real.pi ^ 4 * δ ^ 2 ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by field_simp [Real.pi_ne_zero]; norm_num)
    linarith
  have hexp1 : Real.exp (-(greenSingularVal 0) ^ 2 * t₁) = 2 * Real.pi ^ 2 * δ := by
    refine (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp ?_
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(greenSingularVal 0) ^ 2 * t₁) =
      -2 * (greenSingularVal 0) ^ 2 * t₁ by push_cast; ring, hexp2]; ring
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlog := Real.log_le_log hδ (hexp1 ▸ le_mul_of_one_le_left hδ.le h2pi)
  rw [Real.log_exp] at hlog
  have ht_ub : (tStar : ℝ) ≤ Real.pi ^ 4 * Real.log δ⁻¹ := by
    have hlam0 : (greenSingularVal 0) ^ 2 = (Real.pi ^ 4)⁻¹ := by
      rw [greenSingularVal_apply]; norm_num; ring
    have hlog' : (greenSingularVal 0) ^ 2 * t₁ ≤ Real.log δ⁻¹ := by rw [Real.log_inv]; linarith
    exact ht_coe ▸ (inv_mul_le_iff₀ (pow_pos Real.pi_pos 4)).mp (hlam0 ▸ hlog')
  have hf_sq : (f (Real.pi ^ 4 * Real.log δ⁻¹)) ^ 2 ≤ (f tStar) ^ 2 :=
    pow_le_pow_left₀ (hf_nn _ (tStar.coe_nonneg.trans ht_ub))
      (hf_anti tStar.coe_nonneg (tStar.coe_nonneg.trans ht_ub) ht_ub) 2
  have hmse_ge : (greenCovEigenval 0 / (2 * (greenSingularVal 0) ^ 2)) *
      (1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (tStar : ℝ))) * (f tStar) ^ 2 ≤
      ∫ ω, ‖(sarMildSolutionL2 greenOp (greenSineLp 0) 0 hβ greenKerPerpBasis
        greenSingularVal greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P := by
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp (greenSineLp 0) 0 0 hβ
        greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bd tStar,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos
        greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf_bd]
    have hterm0 := (summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bd tStar).le_tsum 0 fun k _ ↦
        modalSarVariance_nonneg (greenCovEigenval_nonneg k) _ _ _
    linarith [modalSarVariance_ge_of_antitoneOn (greenSingularVal_pos 0)
      (greenCovEigenval_nonneg 0) hf_nn hf_anti tStar,
      sq_nonneg ‖showalterMean greenOp (greenSineLp 0) 0 tStar - 0‖]
  have hcoef : greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2) ≤
      (greenCovEigenval 0 / (2 * (greenSingularVal 0) ^ 2)) *
        (1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (tStar : ℝ))) := by
    calc greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2)
        = (greenCovEigenval 0 / (2 * (greenSingularVal 0) ^ 2)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1_half
          (div_nonneg (greenCovEigenval_nonneg 0) (by positivity))
  refine ⟨hinit, (mul_le_mul hcoef hf_sq (sq_nonneg _)
    (mul_nonneg (div_nonneg (greenCovEigenval_nonneg 0) (by positivity))
      (by linarith))).trans hmse_ge⟩

private lemma holderNegPow_props {p : ℝ} (hp : 0 < p) :
    let f : ℝ → ℝ := fun s ↦ (1 + max s 0) ^ (-p)
    IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧ (∀ s ≥ 0, 0 ≤ f s) ∧
      AntitoneOn f (Set.Ici 0) ∧ ∀ s > 0, |f s| ≤ holderIndex p s⁻¹ := by
  intro f
  have hcont : Continuous f :=
    (continuous_const.add (continuous_id.max continuous_const)).rpow_const
      fun s ↦ Or.inl (by change 1 + max s 0 ≠ 0; linarith [le_max_right s 0])
  have hf_bd : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi hcont.continuousOn)
      (M := 1) fun s _ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [le_max_right s 0]) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right s 0]) (by linarith)
  have hf_tend : Tendsto f atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp <| tendsto_const_nhds.add_atTop <| tendsto_id.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact (max_eq_left hs).symm)
  have hf_nn : ∀ s ≥ 0, 0 ≤ f s := fun s _ ↦ Real.rpow_nonneg (by linarith [le_max_right s 0]) _
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun a ha b hb hab ↦ by
    dsimp only [f]; rw [max_eq_left ha, max_eq_left hb]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp ha]) (by linarith) (by linarith)
  refine ⟨hf_bd, hf_tend, hf_nn, hf_anti, fun s hs ↦ ?_⟩
  dsimp only [f]
  rw [max_eq_left hs.le, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    holderIndex_of_pos p (inv_pos.mpr hs), Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
  exact Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)

private lemma concaveLogDec_props {μ : ℝ} (hμ : 0 < μ) :
    let f : ℝ → ℝ := fun s ↦ min 1 (concaveLogIndex μ (max s 1)⁻¹)
    IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧ (∀ s ≥ 0, 0 ≤ f s) ∧
      AntitoneOn f (Set.Ici 0) ∧ ∀ s > 0, |f s| ≤ concaveLogIndex μ s⁻¹ := by
  intro f
  have hidx := isIndexFunction_concaveLogIndex hμ
  have hcont : Continuous f :=
    continuous_const.min (hidx.continuousOn.comp_continuous
      ((continuous_id.max continuous_const).inv₀ fun s ↦ by
        change max s 1 ≠ 0; exact (lt_max_of_lt_right zero_lt_one).ne') fun s ↦
        inv_pos.mpr (lt_max_of_lt_right zero_lt_one))
  have hf_nn_all : ∀ s : ℝ, 0 ≤ f s := fun s ↦
    le_min zero_le_one (hidx.nonneg (inv_pos.mpr (lt_max_of_lt_right zero_lt_one)))
  have hf_bd : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi hcont.continuousOn)
      (M := 1) fun s _ ↦ by rw [abs_of_nonneg (hf_nn_all s)]; exact min_le_left _ _
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hmax : Tendsto (fun s : ℝ ↦ max s 1) atTop atTop := tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs; exact (max_eq_left hs).symm)
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).min (hidx.tendsto_inv_atTop.comp hmax)
    rwa [min_eq_right zero_le_one] at ht
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun a _ b _ hab ↦ min_le_min le_rfl
    (hidx.monotoneOn (inv_pos.mpr (lt_max_of_lt_right zero_lt_one))
      (inv_pos.mpr (lt_max_of_lt_right zero_lt_one))
      (inv_anti₀ (lt_max_of_lt_right zero_lt_one) (max_le_max hab le_rfl)))
  refine ⟨hf_bd, hf_tend, fun s _ ↦ hf_nn_all s, hf_anti, fun s hs ↦ ?_⟩
  rw [abs_of_nonneg (hf_nn_all s)]
  exact (min_le_right _ _).trans (hidx.monotoneOn (inv_pos.mpr (lt_max_of_lt_right zero_lt_one))
    (inv_pos.mpr hs) (inv_anti₀ hs (le_max_left s 1)))

private lemma exists_greenSingularVal_sq_between {T : ℝ} (hT_pos : 0 < T)
    (hT_lt : T < (greenSingularVal 1) ^ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ T / 16 ≤ (greenSingularVal k) ^ 2 ∧ (greenSingularVal k) ^ 2 ≤ T := by
  have hex : ∃ j : ℕ, 1 ≤ j ∧ (greenSingularVal j) ^ 2 ≤ T := by
    have htend : Tendsto (fun j : ℕ ↦ (greenSingularVal j) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using tendsto_greenSingularVal.pow 2
    obtain ⟨j, hj_lt, hj1⟩ :=
      ((htend.eventually (gt_mem_nhds hT_pos)).and (eventually_ge_atTop (1 : ℕ))).exists
    exact ⟨j, hj1, hj_lt.le⟩
  classical
  set k : ℕ := Nat.find hex
  have hk_spec : 1 ≤ k ∧ (greenSingularVal k) ^ 2 ≤ T := Nat.find_spec hex
  have hk_ge2 : 2 ≤ k := by
    by_contra! hlt
    have hk1 : k = 1 := by omega
    rw [hk1] at hk_spec; linarith [hk_spec.2]
  have hkm1_gt : T < (greenSingularVal (k - 1)) ^ 2 := by
    by_contra! hle; exact Nat.find_min hex (Nat.sub_lt hk_spec.1 zero_lt_one) ⟨by omega, hle⟩
  have hrat := greenSingularVal_sq_ratio_le (k - 1)
  rw [Nat.sub_add_cancel hk_spec.1] at hrat
  exact ⟨k, hk_spec.1, by linarith, hk_spec.2⟩

private lemma greenOp_mode0_stoppingTimeMSE_f_le {f : ℝ → ℝ} (hf_bd : IsBoundedAuxFun f)
    (hf_tend : Tendsto f atTop (𝓝 0)) (hf_nn : ∀ s ≥ 0, 0 ≤ f s)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure} {δ : ℝ}
    (hδ : 0 < δ) (hδ_lt : δ < 1 / (6 * Real.pi ^ 2)) (hyδ : ‖yδ - 0‖ ≤ δ)
    (hinit : 2 * δ < ‖greenOp (greenSineLp 0) - yδ‖) :
    f (stoppingTimeMSE greenOp (greenSineLp 0) yδ
      isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis greenSingularVal
      greenCovEigenval f 2 δ : ℝ) ≤ 2 * Real.sqrt 2 * Real.pi ^ 2 * δ := by
  let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
  obtain ⟨_, hroot⟩ := exists_root_discrepancyMSE isSingularBasis_greenOp greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval (map_zero greenOp) hβ hf_bd hf_tend
    (by norm_num : (1 : ℝ) < 2) hδ hyδ hinit
  set t := stoppingTimeMSE greenOp (greenSineLp 0) yδ hβ greenKerPerpBasis greenSingularVal
    greenCovEigenval f 2 δ
  rw [discrepancyMSE_eq isSingularBasis_greenOp greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval (greenSineLp 0) yδ hβ hf_bd] at hroot
  dsimp only at hroot
  have hvar0_le_sum := greenOp_var_term0_le hf_bd t le_rfl
  have hterm0_nn : 0 ≤ (greenSingularVal 0) ^ 2 *
      modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t :=
    mul_nonneg (sq_nonneg _) (modalSarVariance_nonneg (greenCovEigenval_nonneg 0) _ _ _)
  have hres_le : ‖greenOp (showalterMean greenOp (greenSineLp 0) yδ t) - yδ‖ ≤ Real.sqrt 2 * δ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith)
  have hAz :=
    norm_apply_exp_neg_smul_gramOp_le_of_res_le (map_zero greenOp) t.coe_nonneg hyδ hres_le
  have hAz_eq : greenOp (NormedSpace.exp (-(t : ℝ) • greenOp.gramOp) (greenSineLp 0 - 0)) =
      (greenSingularVal 0 * Real.exp (-(greenSingularVal 0) ^ 2 * (t : ℝ))) • greenSineLp 0 := by
    rw [sub_zero, ← coe_greenKerPerpBasis_apply 0,
      exp_neg_smul_gramOp_apply_u isSingularBasis_greenOp (t : ℝ) 0, coe_greenKerPerpBasis_apply 0,
      map_smul, greenOp_greenSineLp 0, smul_smul, mul_comm]
  have hAz_norm : ‖greenOp (NormedSpace.exp (-(t : ℝ) • greenOp.gramOp) (greenSineLp 0 - 0))‖ =
      (1 / Real.pi ^ 2) * Real.exp (-(greenSingularVal 0) ^ 2 * (t : ℝ)) := by
    rw [hAz_eq, norm_smul, orthonormal_greenSineLp.1 0, mul_one,
      Real.norm_of_nonneg (mul_nonneg (greenSingularVal_pos 0).le (Real.exp_pos _).le),
      greenSingularVal_apply]; push_cast; ring
  rw [hAz_norm] at hAz
  have hexp_le : Real.exp (-(greenSingularVal 0) ^ 2 * (t : ℝ)) ≤ Real.exp (-1 / 2) := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := (sq_lt_sq₀ (Real.exp_pos _).le zero_le_two).mp <| by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) h2
    have h6 : δ * (6 * Real.pi ^ 2) < 1 := (lt_div_iff₀ (by positivity [Real.pi_pos])).mp hδ_lt
    have hpi2 : 0 ≤ δ * Real.pi ^ 2 := by positivity
    have h1 : (Real.sqrt 2 + 1) * δ ≤ (1 / Real.pi ^ 2) * (1 / 2) := by
      rw [show (1 / Real.pi ^ 2) * (1 / 2) = 1 / (2 * Real.pi ^ 2) by ring,
        le_div_iff₀ (by positivity [Real.pi_pos])]
      nlinarith
    exact (le_of_mul_le_mul_left (hAz.trans h1) (by positivity [Real.pi_pos])).trans hexp_half.le
  have ht_lb : 1 / (2 * (greenSingularVal 0) ^ 2) ≤ (t : ℝ) :=
    (div_le_iff₀' (by positivity [greenSingularVal_pos 0])).mpr
      (by linarith [Real.exp_le_exp.mp hexp_le])
  have hexp_1 : 1 / 2 ≤ 1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)) := by
    have h1 := (div_le_iff₀' (by positivity [greenSingularVal_pos 0])).mp ht_lb
    have hexp1 := Real.exp_le_exp.mpr (by linarith : -2 * (greenSingularVal 0) ^ 2 * (t : ℝ) ≤ -1)
    rw [Real.exp_neg] at hexp1
    nlinarith [inv_anti₀ zero_lt_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)]
  have hvar_ub : (greenSingularVal 0) ^ 2 *
      modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t ≤ 2 * δ ^ 2 := by
    linarith [sq_nonneg ‖greenOp (showalterMean greenOp (greenSineLp 0) yδ t) - yδ‖]
  have hvar_lb := modalSarVariance_ge_of_antitoneOn (greenSingularVal_pos 0)
    (greenCovEigenval_nonneg 0) hf_nn hf_anti t
  have hcoef : (greenCovEigenval 0 / (2 * (greenSingularVal 0) ^ 2)) *
      (greenSingularVal 0) ^ 2 = 1 / (2 * Real.pi ^ 4) := by
    rw [greenCovEigenval_apply, greenSingularVal_apply]; push_cast
    field_simp [Real.pi_ne_zero]; ring
  have hpi4 : 1 / (4 * Real.pi ^ 4) ≤ ((greenCovEigenval 0 / (2 * (greenSingularVal 0) ^ 2)) *
      (1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)))) * (greenSingularVal 0) ^ 2 := by
    calc 1 / (4 * Real.pi ^ 4) = 1 / (2 * Real.pi ^ 4) * (1 / 2) := by ring
      _ ≤ 1 / (2 * Real.pi ^ 4) * (1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_1 (by positivity)
      _ = _ := by rw [← hcoef]; ring
  have hfsq : (1 / (4 * Real.pi ^ 4)) * (f t) ^ 2 ≤ 2 * δ ^ 2 := by
    have h1 : ((greenCovEigenval 0 / (2 * (greenSingularVal 0) ^ 2)) *
        (1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)))) * (greenSingularVal 0) ^ 2 *
        (f t) ^ 2 ≤ (greenSingularVal 0) ^ 2 *
        modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t :=
      (mul_le_mul_of_nonneg_left hvar_lb (sq_nonneg _)).trans_eq' (by ring)
    exact (mul_le_mul_of_nonneg_right hpi4 (sq_nonneg _)).trans (h1.trans hvar_ub)
  have hf_sq2 : (f t) ^ 2 ≤ (2 * Real.sqrt 2 * Real.pi ^ 2 * δ) ^ 2 := calc
    (f t) ^ 2 = 4 * Real.pi ^ 4 * ((1 / (4 * Real.pi ^ 4)) * (f t) ^ 2) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ 4 * Real.pi ^ 4 * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left hfsq (by positivity)
    _ = (2 * Real.sqrt 2 * Real.pi ^ 2 * δ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  exact (sq_le_sq₀ (hf_nn t t.coe_nonneg) (by positivity)).mp hf_sq2

private noncomputable def greenModeK (T_f : ℝ → ℝ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 0 < T_f δ ∧ T_f δ < (greenSingularVal 1) ^ 2 then
    Nat.find (show ∃ k : ℕ, 1 ≤ k ∧ T_f δ / 16 ≤ (greenSingularVal k) ^ 2 ∧
      (greenSingularVal k) ^ 2 ≤ T_f δ from exists_greenSingularVal_sq_between h.1 h.2)
  else 1

private noncomputable def greenModeKYδ (T_f : ℝ → ℝ) (δ : ℝ) :
    MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  δ • greenSineLp (greenModeK T_f δ)

private lemma norm_greenModeKYδ_sub_zero (T_f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖greenModeKYδ T_f δ - 0‖ ≤ δ := by
  rw [sub_zero, greenModeKYδ, norm_smul, orthonormal_greenSineLp.1 _, mul_one,
    Real.norm_of_nonneg hδ]

private lemma greenModeK_spec {T_f : ℝ → ℝ} {δ : ℝ} (hpos : 0 < T_f δ)
    (hlt : T_f δ < (greenSingularVal 1) ^ 2) :
    1 ≤ greenModeK T_f δ ∧ T_f δ / 16 ≤ (greenSingularVal (greenModeK T_f δ)) ^ 2 ∧
      (greenSingularVal (greenModeK T_f δ)) ^ 2 ≤ T_f δ := by
  classical
  dsimp only [greenModeK]
  split_ifs with hcond
  · exact Nat.find_spec (exists_greenSingularVal_sq_between hpos hlt)
  · exact absurd ⟨hpos, hlt⟩ hcond

private lemma greenOp_chi2_mse_lb_from_tStar_lb {f T_f : ℝ → ℝ} (hf_bd : IsBoundedAuxFun f)
    {c_t δ_cut : ℝ} (hct : 0 < c_t) (hcut : 0 < δ_cut) (hT_pos : ∀ δ > 0, 0 < T_f δ)
    (hT_small : ∃ δ_lam > 0, ∀ δ ∈ Set.Ioo 0 δ_lam, T_f δ < (greenSingularVal 1) ^ 2)
    (ht_lb : ∀ (yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure) (δ : ℝ),
      0 < δ → δ < δ_cut → ‖yδ - 0‖ ≤ δ → 2 * δ < ‖greenOp (greenSineLp 0) - yδ‖ →
      c_t / T_f δ ≤ (stoppingTimeMSE greenOp (greenSineLp 0) yδ
        isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis greenSingularVal
        greenCovEigenval f 2 δ : ℝ)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let yδ := greenModeKYδ T_f
    let c₂ : ℝ := (1 - Real.exp (-c_t / 16)) ^ 2
    0 < c₂ ∧ (∀ δ > 0, ‖yδ δ - 0‖ ≤ δ) ∧
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp (greenSineLp 0) - yδ δ‖) ∧
      ∃ δ_all > 0, ∀ δ ∈ Set.Ioo 0 δ_all,
        let tStar := stoppingTimeMSE greenOp (greenSineLp 0) (yδ δ) hβ greenKerPerpBasis
          greenSingularVal greenCovEigenval f 2 δ
        c₂ * δ ^ 2 / T_f δ ≤
          ∫ ω, ‖(sarMildSolutionL2 greenOp (greenSineLp 0) (yδ δ) hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P := by
  intro P hβ yδ c₂
  obtain ⟨δ_lam, hδ_lam_pos, hTf_small⟩ := hT_small
  refine ⟨sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))),
    fun δ hδ ↦ norm_greenModeKYδ_sub_zero T_f hδ.le,
    ⟨1 / (4 * Real.pi ^ 2), by positivity [Real.pi_pos], fun δ hδ ↦ greenOp_mode0_init_gt hδ.2
      (by simpa only [sub_zero] using norm_greenModeKYδ_sub_zero T_f hδ.1.le)⟩,
    min δ_cut (min δ_lam (1 / (4 * Real.pi ^ 2))),
    lt_min hcut (lt_min hδ_lam_pos (by positivity [Real.pi_pos])), fun δ hδ ↦ ?_⟩
  dsimp only
  set tStar := stoppingTimeMSE greenOp (greenSineLp 0) (yδ δ) hβ greenKerPerpBasis
    greenSingularVal greenCovEigenval f 2 δ
  have hyδ_le := norm_greenModeKYδ_sub_zero T_f hδ.1.le
  have hinit := greenOp_mode0_init_gt (yδ := yδ δ)
    (hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    (by simpa only [sub_zero] using hyδ_le)
  have hlb := ht_lb (yδ δ) δ hδ.1 (hδ.2.trans_le (min_le_left _ _)) hyδ_le hinit
  have hT_p := hT_pos δ hδ.1
  have hT_lt := hTf_small δ ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hk1, hk_lo, hk_hi⟩ := greenModeK_spec hT_p hT_lt
  rw [bias_variance_decomposition_sarMildSolutionL2 greenOp (greenSineLp 0) 0 (yδ δ)
    hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval hf_bd tStar]
  have hprod_ge : c_t / 16 ≤ (greenSingularVal (greenModeK T_f δ)) ^ 2 * (tStar : ℝ) :=
    (mul_le_mul hk_lo hlb (div_nonneg hct.le hT_p.le) (sq_nonneg _)).trans_eq'
      (by field_simp [hT_p.ne'])
  have hcoord : ⟪showalterMean greenOp (greenSineLp 0) (yδ δ) tStar - 0,
      greenSineLp (greenModeK T_f δ)⟫_ℝ =
      ((1 - Real.exp (-(greenSingularVal (greenModeK T_f δ)) ^ 2 * (tStar : ℝ))) /
        greenSingularVal (greenModeK T_f δ)) * δ := by
    have h0k : ⟪greenSineLp 0, greenSineLp (greenModeK T_f δ)⟫_ℝ = 0 :=
      (orthonormal_iff_ite.mp orthonormal_greenSineLp 0 _).trans
        (ite_eq_right_iff.mpr fun h ↦ by omega)
    have hkk : ⟪yδ δ, greenSineLp (greenModeK T_f δ)⟫_ℝ = δ := by
      simp [yδ, greenModeKYδ, real_inner_smul_left, orthonormal_greenSineLp.1 _]
    have h1 := inner_u_showalterMean isSingularBasis_greenOp (greenSineLp 0)
      (yδ δ) (tStar : ℝ) (greenModeK T_f δ)
    rw [coe_greenKerPerpBasis_apply _, h0k, hkk, mul_zero, zero_add] at h1; rwa [sub_zero]
  have hinner_le : |⟪showalterMean greenOp (greenSineLp 0) (yδ δ) tStar - 0,
      greenSineLp (greenModeK T_f δ)⟫_ℝ| ≤
      ‖showalterMean greenOp (greenSineLp 0) (yδ δ) tStar - 0‖ := by
    simpa only [orthonormal_greenSineLp.1 _, mul_one] using
      abs_real_inner_le_norm (showalterMean greenOp (greenSineLp 0) (yδ δ) tStar - 0)
        (greenSineLp (greenModeK T_f δ))
  have hsq_num : c₂ ≤
      (1 - Real.exp (-(greenSingularVal (greenModeK T_f δ)) ^ 2 * (tStar : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1) 2
  have hsq_norm : ((1 - Real.exp (-(greenSingularVal (greenModeK T_f δ)) ^ 2 * (tStar : ℝ))) ^ 2 /
        (greenSingularVal (greenModeK T_f δ)) ^ 2) * δ ^ 2 ≤
      ‖showalterMean greenOp (greenSineLp 0) (yδ δ) tStar - 0‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hinner_le 2
    rwa [hcoord, sq_abs, mul_pow, div_pow] at h1
  have hbias : c₂ * δ ^ 2 / T_f δ ≤ ‖showalterMean greenOp (greenSineLp 0) (yδ δ) tStar - 0‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_right (div_le_div₀ (sq_nonneg _) hsq_num
      (sq_pos_of_pos (greenSingularVal_pos _)) hk_hi) (sq_nonneg _)).trans hsq_norm).trans_eq'
      (by ring)
  linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖(sarNoiseL2 hβ greenKerPerpBasis
    greenSingularVal greenCovEigenval f tStar) ω‖]

private lemma exists_exp_neg_rpow_gt_mul_rpow {δ_cut c₁ μ K C : ℝ}
    (hcut : 0 < δ_cut) (hc₁ : 0 < c₁) (hμ : 0 < μ) (hC : 0 < C) :
    ∃ δ ∈ Set.Ioo 0 δ_cut, δ ≤ Real.exp (-1) ∧ C * δ ^ (-K) < Real.exp (c₁ * δ ^ (-1 / μ)) := by
  let m : ℕ := Nat.ceil (K * μ) + 1
  have hpow_gt : K < (m : ℝ) / μ :=
    (lt_div_iff₀ hμ).mpr (lt_of_le_of_lt (Nat.le_ceil _) (by norm_num [m]))
  let c_m : ℝ := c₁ ^ m / (Nat.factorial m : ℝ)
  have hcm_pos : 0 < c_m := div_pos (pow_pos hc₁ m) (by exact_mod_cast Nat.factorial_pos m)
  let δ : ℝ := min (δ_cut / 2) (min (Real.exp (-1)) ((c_m / (2 * C)) ^ (1 / ((m : ℝ) / μ - K))))
  have hδ_pos : 0 < δ := by positivity [sub_pos.mpr hpow_gt]
  have hexp_m : c_m * δ ^ (-(m : ℝ) / μ) ≤ Real.exp (c₁ * δ ^ (-1 / μ)) := by
    refine (Real.pow_div_factorial_le_exp (c₁ * δ ^ (-1 / μ)) (by positivity) m).trans_eq' ?_
    rw [mul_pow, div_mul_eq_mul_div, mul_comm (c₁ ^ m), mul_div_assoc, ← Real.rpow_natCast,
      ← Real.rpow_mul hδ_pos.le, show (-1 / μ) * (m : ℝ) = -(m : ℝ) / μ by ring]; ring
  have hδ_gap : δ ^ ((m : ℝ) / μ - K) ≤ c_m / (2 * C) := by
    refine (Real.rpow_le_rpow hδ_pos.le ((min_le_right _ _).trans (min_le_right _ _))
      (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), mul_comm ((1 : ℝ) / ((m : ℝ) / μ - K)), mul_one_div,
      div_self (sub_pos.mpr hpow_gt).ne', Real.rpow_one]
  have hstrict : C * δ ^ (-K) < c_m * δ ^ (-(m : ℝ) / μ) := by
    have hsplit : δ ^ (-K) = δ ^ ((m : ℝ) / μ - K) * δ ^ (-(m : ℝ) / μ) := by
      rw [← Real.rpow_add hδ_pos]; congr 1; ring
    have h1 : C * δ ^ (-K) ≤ (c_m / 2) * δ ^ (-(m : ℝ) / μ) := by
      calc C * δ ^ (-K) = (C * δ ^ ((m : ℝ) / μ - K)) * δ ^ (-(m : ℝ) / μ) := by
            rw [hsplit]; ring
        _ ≤ (C * (c_m / (2 * C))) * δ ^ (-(m : ℝ) / μ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_gap hC.le)
              (Real.rpow_nonneg hδ_pos.le _)
        _ = (c_m / 2) * δ ^ (-(m : ℝ) / μ) := by field_simp [hC.ne']
    exact h1.trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hδ_pos _))
  exact ⟨δ, ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hcut)⟩,
    (min_le_right _ _).trans (min_le_left _ _), hstrict.trans_le hexp_m⟩

/-- **Literal disproof 1 of Theorem 3(i) for `χ₁` with Hölder source**:
for every `p > 0`, on `(greenOp, greenCovOp)` with `x₀ = greenSineLp 0`, `x_dag = 0`, `y = 0`,
`yδ = 0`, `τ = 2`, and `f(s) = (1 + max s 0) ^ (-p)` satisfying all literal hypotheses, the MSE
at `t*₁` decays no faster than `(log δ⁻¹)^(-2p)`, contradicting `O(δ ^ (4p / (2p + 1)))`. -/
theorem not_literal_thmPosteriori_chi1_holder {p : ℝ} (hp : 0 < p) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure := greenSineLp 0
    let f : ℝ → ℝ := fun s ↦ (1 + max s 0) ^ (-p)
    ∃ ρ > 0, HasSourceCondition greenOp x₀ 0 (holderIndex p) ρ ∧
      IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s > 0, |f s| ≤ holderIndex p s⁻¹) ∧
      greenOp x₀ ≠ 0 ∧
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - 0‖) ∧
      ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        2 * δ < ‖greenOp x₀ - 0‖ →
        let tStar : ℝ≥0 := (stoppingTimeMean greenOp x₀ 0 2 δ).toNNReal
        ∫ ω, ‖(sarMildSolutionL2 greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P ≤ C * δ ^ (4 * p / (2 * p + 1)) := by
  intro P hβ x₀ f
  obtain ⟨hρ_pos, hsrc⟩ := hasSourceCondition_greenSineLp_zero (isIndexFunction_holderIndex hp)
  obtain ⟨hf_bd, hf_tend, hf_nn, hf_anti, hf_idx⟩ := holderNegPow_props hp
  have hx₀_ne : greenOp x₀ ≠ 0 := by
    have hnorm : ‖greenOp x₀‖ = 1 / Real.pi ^ 2 := by
      simpa only [x₀, sub_zero, one_smul, abs_one] using greenOp_mode0_norm 1
    exact norm_pos_iff.mp (hnorm ▸ by positivity [Real.pi_pos])
  refine ⟨_, hρ_pos, hsrc, hf_bd, hf_tend, hf_idx, hx₀_ne,
    ⟨1 / (4 * Real.pi ^ 2), by positivity [Real.pi_pos], fun δ hδ ↦
      greenOp_mode0_init_gt (yδ := 0) hδ.2 (by simp [hδ.1.le])⟩, ?_⟩
  rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
  let r : ℝ := 1 / (2 * p + 1)
  have hr_pos : 0 < r := by positivity
  let c₀ : ℝ := (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2)) *
    (1 + Real.pi ^ 4) ^ (-2 * p) * r ^ (2 * p)
  have hc₀_pos : 0 < c₀ :=
    by positivity [greenCovEigenval_pos 0, greenSingularVal_pos 0, Real.pi_pos]
  let δ : ℝ := min (δ₀ / 2) (min (1 / (4 * Real.pi ^ 2)) ((c₀ / (2 * C)) ^ ((2 * p + 1) / (2 * p))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_pi : δ ≤ 1 / (4 * Real.pi ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hinit, hmse_lb_f⟩ := greenOp_mode0_chi1_mse_lb hf_bd hf_nn hf_anti hδ_pos hδ_le_pi
  have hmse := hrate δ ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)⟩ hinit
  have hlog_ge1 : 1 ≤ Real.log δ⁻¹ :=
    log_inv_ge_one_of_le_exp hδ_pos (hδ_le_pi.trans (by
      rw [one_div, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 1)
        (by nlinarith [Real.pi_gt_three, Real.exp_one_lt_d9])))
  have h1t_le : 1 + Real.pi ^ 4 * Real.log δ⁻¹ ≤ (1 + Real.pi ^ 4) * Real.log δ⁻¹ := by
    nlinarith [hlog_ge1]
  have hf_lb : (1 + Real.pi ^ 4) ^ (-2 * p) * (Real.log δ⁻¹) ^ (-2 * p) ≤
      (f (Real.pi ^ 4 * Real.log δ⁻¹)) ^ 2 := by
    have harg_nn : 0 ≤ Real.pi ^ 4 * Real.log δ⁻¹ := by positivity
    have hft : ((1 + Real.pi ^ 4) * Real.log δ⁻¹) ^ (-p) ≤ f (Real.pi ^ 4 * Real.log δ⁻¹) := by
      dsimp only [f]; rw [max_eq_left harg_nn]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h1t_le (by linarith)
    refine (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hft 2).trans_eq' ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (-p) * ((2 : ℕ) : ℝ) = -2 * p by ring, Real.mul_rpow (by positivity) (by positivity)]
  have hlog_rpow_lb : r ^ (2 * p) * δ ^ (2 * p * r) ≤ (Real.log δ⁻¹) ^ (-2 * p) := by
    have h1 := log_le_inv_mul_rpow (inv_pos.mpr hδ_pos) hr_pos
    rw [Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le] at h1
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -2 * p ≤ 0)).trans_eq' ?_
    rw [Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (Real.rpow_nonneg hδ_pos.le _),
      Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, ← Real.rpow_mul hδ_pos.le]
    congr 1 <;> ring_nf
  have hmse_lb : c₀ * δ ^ (2 * p / (2 * p + 1)) ≤
      ∫ ω, ‖(sarMildSolutionL2 greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
        greenCovEigenval f (stoppingTimeMean greenOp x₀ 0 2 δ).toNNReal) ω - 0‖ ^ 2 ∂P := by
    have hc_nn : 0 ≤ greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2) :=
      div_nonneg (greenCovEigenval_nonneg 0) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hf_lb hc_nn
    have h2 : c₀ * δ ^ (2 * p * r) ≤ (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2)) *
        ((1 + Real.pi ^ 4) ^ (-2 * p) * (Real.log δ⁻¹) ^ (-2 * p)) := by
      calc c₀ * δ ^ (2 * p * r)
          = (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2) *
              (1 + Real.pi ^ 4) ^ (-2 * p)) * (r ^ (2 * p) * δ ^ (2 * p * r)) := by
            dsimp only [c₀]; ring
        _ ≤ (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2) *
              (1 + Real.pi ^ 4) ^ (-2 * p)) * (Real.log δ⁻¹) ^ (-2 * p) :=
            mul_le_mul_of_nonneg_left hlog_rpow_lb (by positivity)
        _ = (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2)) *
              ((1 + Real.pi ^ 4) ^ (-2 * p) * (Real.log δ⁻¹) ^ (-2 * p)) := by ring
    rw [show 2 * p / (2 * p + 1) = 2 * p * r by dsimp only [r]; ring]
    exact (h2.trans h1).trans hmse_lb_f
  have hδ_le : δ ≤ (c₀ / (2 * C)) ^ (1 / (2 * p / (2 * p + 1))) := by
    rw [one_div_div]
    exact (min_le_right _ _).trans (min_le_right _ _)
  exact rpow_contra_of_le_gap hc₀_pos hC_pos hδ_pos (by positivity) hδ_le
    ((hmse_lb.trans hmse).trans_eq (by congr 2; ring))

/-- **Literal disproof 2 of Theorem 3(ii) for `χ₁` with logarithmic
source**: for every `μ > 0`, with `f(s) = min 1 (concaveLogIndex μ (max s 1)⁻¹)` satisfying
`|f s| ≤ concaveLogIndex μ s⁻¹`, the MSE at `t*₁` decays no faster than
`(log (log δ⁻¹)) ^ (-2μ)`, refuting `O((log δ⁻¹) ^ (-2μ))`. -/
theorem not_literal_thmPosteriori_chi1_concaveLog {μ : ℝ} (hμ : 0 < μ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure := greenSineLp 0
    let f : ℝ → ℝ := fun s ↦ min 1 (concaveLogIndex μ (max s 1)⁻¹)
    ∃ ρ > 0, HasSourceCondition greenOp x₀ 0 (concaveLogIndex μ) ρ ∧
      IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s > 0, |f s| ≤ concaveLogIndex μ s⁻¹) ∧
      greenOp x₀ ≠ 0 ∧
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - 0‖) ∧
      ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        2 * δ < ‖greenOp x₀ - 0‖ →
        let tStar : ℝ≥0 := (stoppingTimeMean greenOp x₀ 0 2 δ).toNNReal
        ∫ ω, ‖(sarMildSolutionL2 greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P ≤ C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  intro P hβ x₀ f
  obtain ⟨hρ_pos, hsrc⟩ := hasSourceCondition_greenSineLp_zero (isIndexFunction_concaveLogIndex hμ)
  obtain ⟨hf_bd, hf_tend, hf_nn, hf_anti, hf_idx⟩ := concaveLogDec_props hμ
  have hx₀_ne : greenOp x₀ ≠ 0 := by
    have hnorm : ‖greenOp x₀‖ = 1 / Real.pi ^ 2 := by
      simpa only [x₀, sub_zero, one_smul, abs_one] using greenOp_mode0_norm 1
    exact norm_pos_iff.mp (hnorm ▸ by positivity [Real.pi_pos])
  refine ⟨_, hρ_pos, hsrc, hf_bd, hf_tend, hf_idx, hx₀_ne,
    ⟨1 / (4 * Real.pi ^ 2), by positivity [Real.pi_pos], fun δ hδ ↦
      greenOp_mode0_init_gt (yδ := 0) hδ.2 (by simp [hδ.1.le])⟩, ?_⟩
  rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
  let c₀ : ℝ := (greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2)) * (2 : ℝ) ^ (-2 * μ)
  have hc₀_pos : 0 < c₀ := by positivity [greenCovEigenval_pos 0, greenSingularVal_pos 0]
  let K : ℝ := (2 * μ + 1) ^ (2 * μ + 1) * (2 * μ) ^ (-(2 * μ + 1))
  let U₀ : ℝ := max (max (Real.log (4 * Real.pi ^ 2) + 1) (Real.log δ₀⁻¹ + 1))
    (Real.exp (max (max (μ + 1) (Real.log (Real.pi ^ 4))) (max 1 (2 * C * K / c₀))))
  let u : ℝ := Real.log U₀ + 1
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hu_exp : U₀ < Real.exp u := by
    dsimp only [u]; rw [Real.exp_add, Real.exp_log hU₀_pos]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hu_ge_inner : max (max (μ + 1) (Real.log (Real.pi ^ 4))) (max 1 (2 * C * K / c₀)) ≤ u := by
    have hle := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hu_exp.le)
    rwa [Real.log_exp, Real.log_exp] at hle
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans ((le_max_right _ _).trans hu_ge_inner))
  let δ : ℝ := Real.exp (-Real.exp u)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hlog_δ : Real.log δ⁻¹ = Real.exp u := by
    dsimp only [δ]; rw [← Real.exp_neg, neg_neg, Real.log_exp]
  have hδ_lt_of : ∀ {A : ℝ}, 0 < A → Real.log A + 1 ≤ U₀ → δ < A⁻¹ := fun {A} hA hlog ↦ by
    have hinv := Real.exp_lt_exp.mpr (by linarith : Real.log A < Real.exp u)
    rw [Real.exp_log hA] at hinv
    exact ((show δ = (Real.exp (Real.exp u))⁻¹ by dsimp only [δ]; rw [Real.exp_neg]) ▸
      inv_strictAnti₀ hA hinv)
  have hδ_lt_δ₀ : δ < δ₀ := (hδ_lt_of (inv_pos.mpr hδ₀_pos)
    ((le_max_right _ _).trans (le_max_left _ _))).trans_eq (inv_inv δ₀)
  have hδ_lt_pi4 : δ ≤ 1 / (4 * Real.pi ^ 2) := (hδ_lt_of (by positivity [Real.pi_pos])
    ((le_max_left _ _).trans (le_max_left _ _))).le.trans_eq (one_div _).symm
  obtain ⟨hinit, hmse_lb_f⟩ := greenOp_mode0_chi1_mse_lb hf_bd hf_nn hf_anti hδ_pos hδ_lt_pi4
  have hmse := hrate δ ⟨hδ_pos, hδ_lt_δ₀⟩ hinit
  have hT_ge : Real.exp (μ + 1) ≤ Real.pi ^ 4 * Real.exp u :=
    (Real.exp_le_exp.mpr ((le_max_left _ _).trans ((le_max_left _ _).trans hu_ge_inner))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith [Real.pi_gt_three])))
  have hT_mem : (Real.pi ^ 4 * Real.exp u)⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
    ⟨inv_pos.mpr (by positivity [Real.pi_pos]), (inv_anti₀ (Real.exp_pos _) hT_ge).trans_eq
      (by rw [← Real.exp_neg]; congr 1; ring)⟩
  have hlog_T : Real.log (Real.pi ^ 4 * Real.exp u) ≤ 2 * u := by
    rw [Real.log_mul (pow_pos Real.pi_pos 4).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith [(le_max_right (μ + 1) (Real.log (Real.pi ^ 4))).trans
      ((le_max_left _ _).trans hu_ge_inner)]
  have hf_lb : (2 : ℝ) ^ (-2 * μ) * u ^ (-2 * μ) ≤ (f (Real.pi ^ 4 * Real.log δ⁻¹)) ^ 2 := by
    have hlogT_ge : 1 < Real.log (Real.pi ^ 4 * Real.exp u) := by
      have := Real.log_le_log (Real.exp_pos _) hT_ge; rw [Real.log_exp] at this; linarith
    have hcon_ge : (2 * u) ^ (-μ) ≤ f (Real.pi ^ 4 * Real.exp u) := by
      dsimp only [f]
      rw [max_eq_left ((Real.one_lt_exp_iff.mpr (by linarith)).le.trans hT_ge),
        concaveLogIndex_of_mem_Ioc μ hT_mem, one_div, inv_inv,
        min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hlogT_ge.le (by linarith))]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hlog_T (by linarith)
    rw [hlog_δ]
    refine (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hcon_ge 2).trans_eq' ?_
    rw [Real.mul_rpow zero_le_two hu_pos.le, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-μ)) 2,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (u ^ (-μ)) 2, ← Real.rpow_mul hu_pos.le]
    congr 1 <;> ring_nf
  have hmse_lb : c₀ * u ^ (-2 * μ) ≤
      ∫ ω, ‖(sarMildSolutionL2 greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
        greenCovEigenval f (stoppingTimeMean greenOp x₀ 0 2 δ).toNNReal) ω - 0‖ ^ 2 ∂P := by
    have hc_nn : 0 ≤ greenCovEigenval 0 / (4 * (greenSingularVal 0) ^ 2) :=
      div_nonneg (greenCovEigenval_nonneg 0) (by positivity)
    exact ((mul_le_mul_of_nonneg_left hf_lb hc_nn).trans_eq' (by dsimp only [c₀]; ring)).trans
      hmse_lb_f
  have hexp_bound : C * (Real.log δ⁻¹) ^ (-2 * μ) ≤ C * K * u ^ (-(2 * μ + 1)) := by
    rw [hlog_δ, ← Real.exp_mul, show u * (-2 * μ) = -(2 * μ * u) by ring]
    have hexp_rpow := exp_neg_le_rpow_neg_local (r := 2 * μ + 1) (u := 2 * μ * u)
      (by linarith) (by positivity)
    rw [Real.mul_rpow (by positivity) hu_pos.le] at hexp_rpow
    exact (mul_le_mul_of_nonneg_left hexp_rpow hC_pos.le).trans_eq (by dsimp only [K]; ring)
  have hu_mul := mul_le_mul_of_nonneg_right (hmse_lb.trans (hmse.trans hexp_bound))
    (Real.rpow_pos_of_pos hu_pos (2 * μ + 1)).le
  rw [mul_assoc, ← Real.rpow_add hu_pos, show -2 * μ + (2 * μ + 1) = 1 by ring, Real.rpow_one,
    mul_assoc (C * K), ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hu_mul
  have hc0_le := mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans ((le_max_right _ _).trans hu_ge_inner)) hc₀_pos.le
  rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hc0_le
  linarith [mul_pos (mul_pos hC_pos (by positivity : 0 < K)) zero_lt_two]

/-- **Literal disproof 3 of Theorem 3(ii) stopping-time bound for `χ₁`**:
for every `μ, p > 0`, there exists `x₀ ∈ R(concaveLogIndex μ (greenOp.gramOp))` and `ρ > 0` such
that `stoppingTimeMean greenOp x₀ 0 2 δ` fails
`O(δ ^ (-2 / (2p + 1)) * (log δ⁻¹) ^ (-2 / (2p + 1)))` (hence also `o(...)`). -/
theorem not_literal_thmPosteriori_chi1_stoppingTime_log {μ p : ℝ} (hμ : 0 < μ) (hp : 0 < p) :
    ∃ (x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure) (ρ : ℝ),
      0 < ρ ∧ HasSourceCondition greenOp x₀ 0 (concaveLogIndex μ) ρ ∧
      greenOp x₀ ≠ 0 ∧
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - 0‖) ∧
      ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        2 * δ < ‖greenOp x₀ - 0‖ →
        stoppingTimeMean greenOp x₀ 0 2 δ ≤
          C * δ ^ (-2 / (2 * p + 1)) * (Real.log δ⁻¹) ^ (-2 / (2 * p + 1)) := by
  let c : ℕ → ℝ := fun j ↦ if 2 ^ Nat.log 2 j = j then ((Nat.log 2 j : ℝ) + 1)⁻¹ else 0
  have hg_sum : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 := by
    have h1 : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      rw [summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℝ))]
      simp only [one_div]
      exact Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    exact h1.congr fun n ↦ by push_cast; rw [one_div, Real.rpow_two, inv_pow]
  have hc_sum : Summable fun j : ℕ ↦ ‖c j‖ ^ (2 : ℝ) := by
    refine summable_of_sum_le (c := ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ ^ 2)
      (fun j ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_
    let s' := s.filter fun j ↦ 2 ^ Nat.log 2 j = j
    have hs_eq : ∑ j ∈ s, ‖c j‖ ^ (2 : ℝ) = ∑ j ∈ s', ((Nat.log 2 j : ℝ) + 1)⁻¹ ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]; split_ifs <;> simp
    rw [hs_eq]
    have hinj : Set.InjOn (fun j : ℕ ↦ Nat.log 2 j) (s' : Set ℕ) := fun a ha b hb hab ↦ by
      dsimp only at hab
      rw [← (Finset.mem_filter.mp ha).2, ← (Finset.mem_filter.mp hb).2, hab]
    rw [← Finset.sum_image (f := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) hinj]
    exact hg_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hc_lp : Memℓp c 2 :=
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hc_sum)
  let w : MeasureTheory.Lp ℝ 2 unitIccMeasure := greenSineBasis.repr.symm ⟨c, hc_lp⟩
  let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure :=
    cfc (indexZeroExt (concaveLogIndex μ)) greenOp.gramOp w
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun z ↦ ⟪greenSineBasis 1, z⟫_ℝ) h0
    rw [inner_zero_right, ← greenSineBasis.repr_apply_apply] at h0'
    change (greenSineBasis.repr (greenSineBasis.repr.symm ⟨c, hc_lp⟩)) 1 = 0 at h0'
    rw [LinearIsometryEquiv.apply_symm_apply] at h0'
    dsimp only [c] at h0'; norm_num [Nat.log_one_right] at h0'
  have hx₀_ne : greenOp x₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun z ↦ ⟪z, greenSineLp 1⟫_ℝ) h0
    rw [inner_zero_left] at h0'
    have hs1 : 0 < (greenSingularVal 1) ^ 2 := sq_pos_of_pos (greenSingularVal_pos 1)
    have hw1 : ⟪w, greenSineLp 1⟫_ℝ = 1 := by
      dsimp only [w]
      rw [real_inner_comm, ← greenSineBasis_apply, ← greenSineBasis.repr_apply_apply]
      change (greenSineBasis.repr (greenSineBasis.repr.symm ⟨c, hc_lp⟩)) 1 = 1
      rw [greenSineBasis.repr.apply_symm_apply]
      dsimp only [c]; norm_num [Nat.log_one_right]
    have hc_u1 := cfc_gramOp_apply_u isSingularBasis_greenOp
      (continuous_indexZeroExt (isIndexFunction_concaveLogIndex hμ)) 1
    rw [coe_greenKerPerpBasis_apply 1, indexZeroExt_of_pos _ hs1] at hc_u1
    have hAx1 : ⟪greenOp x₀, greenSineLp 1⟫_ℝ =
        greenSingularVal 1 * concaveLogIndex μ ((greenSingularVal 1) ^ 2) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        isSelfAdjoint_greenOp.star_eq, greenOp_greenSineLp 1, real_inner_smul_right]
      dsimp only [x₀]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (cfc_predicate (indexZeroExt (concaveLogIndex μ)) greenOp.gramOp).star_eq, hc_u1,
        real_inner_smul_right, hw1, mul_one]
    have hpos : 0 < greenSingularVal 1 * concaveLogIndex μ ((greenSingularVal 1) ^ 2) :=
      mul_pos (greenSingularVal_pos 1) ((isIndexFunction_concaveLogIndex hμ).pos hs1)
    linarith
  have hnorm_pos : 0 < ‖greenOp x₀ - 0‖ := by
    rw [sub_zero]; exact norm_pos_iff.mpr hx₀_ne
  refine ⟨x₀, ‖w‖, norm_pos_iff.mpr hw_ne,
    (hasSourceCondition_def _ _ _ _ _).mpr ⟨w, le_rfl, by rw [sub_zero]⟩, hx₀_ne,
    ⟨‖greenOp x₀ - 0‖ / 2, half_pos hnorm_pos, fun δ hδ ↦ by linarith [hδ.2]⟩, ?_⟩
  rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
  let α : ℝ := 2 / (2 * p + 1)
  have hα_pos : 0 < α := by positivity
  let η : ℝ := (1 - α / 2) / 2
  have hα_lt2 : α < 2 := (div_lt_iff₀ (by positivity : 0 < 2 * p + 1)).mpr (by linarith)
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hgap_pos : 0 < 1 - (α / 2 + η) := by dsimp only [η]; linarith
  let r : ℝ := η / (α * (μ + 1))
  have hr_pos : 0 < r := div_pos hη_pos (mul_pos hα_pos (by linarith))
  let C_log : ℝ := 2 * (Real.log 2)⁻¹ * (2 ^ r * r⁻¹) ^ (μ + 1)
  let C₁ : ℝ := 4 * Real.exp (1 / 2) * C_log
  have hC₁_pos : 0 < C₁ := by positivity [Real.log_pos one_lt_two]
  let C₂ : ℝ := C * C₁ ^ α * 2 ^ (α / 2)
  let k : ℕ → ℕ := fun n ↦ 2 ^ n
  let s : ℕ → ℝ := fun n ↦ (greenSingularVal (k n)) ^ 2
  let t : ℕ → ℝ := fun n ↦ 1 / (2 * s n)
  let δ : ℕ → ℝ := fun n ↦
    (1 / 4) * greenSingularVal (k n) * Real.exp (-1 / 2) * concaveLogIndex μ (s n) * ((n : ℝ) + 1)⁻¹
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ sq_pos_of_pos (greenSingularVal_pos (k n))
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity [hs_pos n]
  have hk_tend : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Function.comp_apply, zero_pow two_ne_zero] using
      (tendsto_greenSingularVal.comp hk_tend).pow 2
  have ht_tend : Tendsto t atTop atTop := by
    have h2s : Tendsto (fun n ↦ 2 * s n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hs_tend.const_mul 2,
        Eventually.of_forall fun n ↦ mul_pos zero_lt_two (hs_pos n)⟩
    exact (tendsto_inv_nhdsGT_zero.comp h2s).congr fun n ↦ by simp [t, one_div]
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    dsimp only [δ]; positivity [greenSingularVal_pos (k n),
      (isIndexFunction_concaveLogIndex hμ).pos (hs_pos n)]
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [zero_mul, Function.comp_apply] using
      (tendsto_greenSingularVal.comp hk_tend).mul_const (concaveLogIndex μ (s 0)))
    rw [Real.norm_of_nonneg (hδ_pos n).le]
    have hcon := (isIndexFunction_concaveLogIndex hμ).monotoneOn (hs_pos n) (hs_pos 0)
      (pow_le_pow_left₀ (greenSingularVal_pos _).le
        (antitone_greenSingularVal Nat.one_le_two_pow) 2)
    have h1 : (1 / 4) * greenSingularVal (k n) * Real.exp (-1 / 2) ≤ greenSingularVal (k n) := by
      nlinarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) ≤ 0),
        (greenSingularVal_pos (k n)).le]
    have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (mul_le_of_le_one_right (by positivity [greenSingularVal_pos (k n),
      (isIndexFunction_concaveLogIndex hμ).nonneg (hs_pos n)]) hn1).trans
      (mul_le_mul h1 hcon ((isIndexFunction_concaveLogIndex hμ).nonneg (hs_pos n))
        (greenSingularVal_pos (k n)).le)
  obtain ⟨n, hn1, hsn_le, hδn_lt, htn_gt⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hs_tend.eventually (Iic_mem_nhds (Real.exp_pos (-μ - 1)))).and
      ((hδ_tend.eventually (gt_mem_nhds (lt_min hδ₀_pos (Real.exp_pos (-1))))).and
        (ht_tend.eventually (eventually_gt_atTop (C₂ ^ ((1 - (α / 2 + η))⁻¹))))))).exists
  have hres_lb : 4 * δ n ≤ ‖greenOp (showalterMean greenOp x₀ 0 (t n)) - 0‖ := by
    have hinner :
        ⟪greenOp (showalterMean greenOp x₀ 0 (t n)) - 0, greenSineLp (k n)⟫_ℝ = 4 * δ n := by
      have hw_coord : ⟪w, greenSineLp (k n)⟫_ℝ = ((n : ℝ) + 1)⁻¹ := by
        dsimp only [w]
        rw [real_inner_comm, ← greenSineBasis_apply, ← greenSineBasis.repr_apply_apply]
        change (greenSineBasis.repr (greenSineBasis.repr.symm ⟨c, hc_lp⟩)) (k n) = _
        rw [greenSineBasis.repr.apply_symm_apply]
        change c (k n) = _; dsimp only [c, k]; rw [Nat.log_pow one_lt_two n]; simp
      have hc_u := cfc_gramOp_apply_u isSingularBasis_greenOp
        (continuous_indexZeroExt (isIndexFunction_concaveLogIndex hμ)) (k n)
      rw [coe_greenKerPerpBasis_apply (k n), indexZeroExt_of_pos _ (hs_pos n)] at hc_u
      have hx0_inner : ⟪x₀, greenSineLp (k n)⟫_ℝ = concaveLogIndex μ (s n) * ((n : ℝ) + 1)⁻¹ := by
        dsimp only [x₀]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (cfc_predicate (indexZeroExt (concaveLogIndex μ)) greenOp.gramOp).star_eq, hc_u,
          real_inner_smul_right, hw_coord]
      have hexp_u := exp_neg_smul_gramOp_apply_u isSingularBasis_greenOp (t n) (k n)
      rw [coe_greenKerPerpBasis_apply (k n)] at hexp_u
      rw [apply_showalterMean_sub, sub_zero,
        show greenOp ∘L greenOp.adjoint = greenOp.gramOp by
          rw [ContinuousLinearMap.gramOp_def, ← ContinuousLinearMap.star_eq_adjoint,
            isSelfAdjoint_greenOp.star_eq],
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (isSelfAdjoint_exp_smul greenOp.isSelfAdjoint_gramOp (-(t n))).star_eq, hexp_u,
        real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_greenOp.star_eq,
        greenOp_greenSineLp (k n), real_inner_smul_right, hx0_inner,
        show -(greenSingularVal (k n)) ^ 2 * t n = -1 / 2 by
          dsimp only [t, s]; field_simp [(hs_pos n).ne']]
      dsimp only [δ]; ring
    have hca := abs_real_inner_le_norm (greenOp (showalterMean greenOp x₀ 0 (t n)) - 0)
      (greenSineLp (k n))
    rw [hinner, orthonormal_greenSineLp.1 (k n), mul_one] at hca
    exact (le_abs_self _).trans hca
  have hinit : 2 * δ n < ‖greenOp x₀ - 0‖ := by
    have hle : ‖greenOp (showalterMean greenOp x₀ 0 (t n)) - 0‖ ≤ ‖greenOp x₀ - 0‖ := by
      rw [apply_showalterMean_sub, sub_zero]
      exact ((NormedSpace.exp (-(t n) • (greenOp ∘L greenOp.adjoint))).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (opNorm_exp_neg_smul_adjGram_le_one greenOp (ht_pos n).le))
    linarith [hδ_pos n]
  have ht_lt_star : t n < stoppingTimeMean greenOp x₀ 0 2 (δ n) := by
    obtain ⟨_, _, _⟩ := exists_unique_root_discrepancyMean (map_zero greenOp)
      (by norm_num : (1 : ℝ) < 2) (hδ_pos n) (by simp [(hδ_pos n).le]) hinit
    by_contra! hle
    have hneg := (strictAnti_discrepancyMean (map_zero greenOp) (by norm_num : (1 : ℝ) < 2)
      (hδ_pos n) (by simp [(hδ_pos n).le]) hinit).antitone hle
    rw [discrepancyMean_def] at hneg; linarith [hδ_pos n]
  have hlog_rpow_le1 : (Real.log (δ n)⁻¹) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (log_inv_ge_one_of_le_exp (hδ_pos n) (hδn_lt.trans_le (min_le_right _ _)).le)
      (neg_nonpos.mpr hα_pos.le)
  have htn_le_δ : t n ≤ C * (δ n) ^ (-α) := by
    have h_eq : (-2 : ℝ) / (2 * p + 1) = -α := by dsimp only [α]; ring
    have h1 := ht_lt_star.le.trans (hrate (δ n) ⟨hδ_pos n, hδn_lt.trans_le (min_le_left _ _)⟩ hinit)
    rw [h_eq] at h1
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg hC_pos.le (Real.rpow_nonneg (hδ_pos n).le _))
      hlog_rpow_le1)
  have hs_inv_eq : (s n)⁻¹ = 2 * t n := by dsimp only [t]; field_simp [(hs_pos n).ne']
  have h2pow_le : (2 : ℝ) ^ n ≤ 2 * t n := by
    have h1 : (2 : ℝ) ^ n ≤ (((2 ^ n : ℕ) : ℝ) + 1) * Real.pi := by
      push_cast; nlinarith [Real.pi_gt_three, pow_pos (by norm_num : (0 : ℝ) < 2) n]
    have hge1 : (1 : ℝ) ≤ (((2 ^ n : ℕ) : ℝ) + 1) * Real.pi := by
      nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) (2 ^ n)]
    rw [← hs_inv_eq]; dsimp only [s, k]
    rw [greenSingularVal_apply, div_pow, one_pow, ← pow_mul, one_div, inv_inv]
    exact h1.trans (le_self_pow₀ hge1 (by norm_num))
  have hlog2t_pos : 0 < Real.log (2 * t n) := by
    have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.pow_le_pow_right two_pos hn1
    exact Real.log_pos (by linarith)
  have hn_le_log : (n : ℝ) + 1 ≤ 2 * (Real.log 2)⁻¹ * Real.log (2 * t n) := by
    have hlog_pow : (n : ℝ) * Real.log 2 ≤ Real.log (2 * t n) := by
      rw [← Real.log_rpow zero_lt_two, Real.rpow_natCast]
      exact Real.log_le_log (by positivity) h2pow_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    calc (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      _ = 2 * (Real.log 2)⁻¹ * ((n : ℝ) * Real.log 2) := by field_simp [hlog2_pos.ne']
      _ ≤ 2 * (Real.log 2)⁻¹ * Real.log (2 * t n) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
  have hδ_inv_le : (δ n)⁻¹ ≤ C₁ * (2 * t n) ^ (1 / 2 : ℝ) * (t n) ^ (η / α) := by
    have hcon_eq : (concaveLogIndex μ (s n))⁻¹ = (Real.log (2 * t n)) ^ μ := by
      rw [concaveLogIndex_of_mem_Ioc μ ⟨hs_pos n, hsn_le⟩, one_div, hs_inv_eq,
        Real.rpow_neg hlog2t_pos.le, inv_inv]
    have hlam_inv : (greenSingularVal (k n))⁻¹ = (2 * t n) ^ (1 / 2 : ℝ) := by
      have hsq : (2 * t n) = ((greenSingularVal (k n))⁻¹) ^ 2 := by
        rw [← hs_inv_eq]; dsimp only [s]; rw [inv_pow]
      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (greenSingularVal_pos _).le)]
      norm_num
    have hprod : (δ n)⁻¹ = 4 * Real.exp (1 / 2) * (2 * t n) ^ (1 / 2 : ℝ) *
        ((Real.log (2 * t n)) ^ μ * ((n : ℝ) + 1)) := by
      dsimp only [δ]
      rw [mul_inv, mul_inv, mul_inv, mul_inv, inv_inv, hcon_eq, hlam_inv,
        show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, show (Real.exp (-1 / 2 : ℝ))⁻¹ = Real.exp (1 / 2) by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, inv_inv]]; ring
    have hpow_log : (Real.log (2 * t n)) ^ (μ + 1) ≤ (2 ^ r * r⁻¹) ^ (μ + 1) * (t n) ^ (η / α) := by
      have h1 : Real.log (2 * t n) ≤ (2 ^ r * r⁻¹) * (t n) ^ r :=
        (log_le_inv_mul_rpow (mul_pos zero_lt_two (ht_pos n)) hr_pos).trans_eq
          (by rw [Real.mul_rpow zero_le_two (ht_pos n).le]; ring)
      refine (Real.rpow_le_rpow hlog2t_pos.le h1 (by positivity : 0 ≤ μ + 1)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (ht_pos n).le _),
        ← Real.rpow_mul (ht_pos n).le, show r * (μ + 1) = η / α by
          dsimp only [r]; field_simp [hα_pos.ne', (by linarith : μ + 1 ≠ 0)]]
    have hlog_comb : (Real.log (2 * t n)) ^ μ * ((n : ℝ) + 1) ≤ C_log * (t n) ^ (η / α) := calc
      (Real.log (2 * t n)) ^ μ * ((n : ℝ) + 1)
          ≤ (Real.log (2 * t n)) ^ μ * (2 * (Real.log 2)⁻¹ * Real.log (2 * t n)) :=
            mul_le_mul_of_nonneg_left hn_le_log (Real.rpow_nonneg hlog2t_pos.le _)
      _ = 2 * (Real.log 2)⁻¹ * (Real.log (2 * t n)) ^ (μ + 1) := by
            rw [Real.rpow_add hlog2t_pos, Real.rpow_one]; ring
      _ ≤ 2 * (Real.log 2)⁻¹ * ((2 ^ r * r⁻¹) ^ (μ + 1) * (t n) ^ (η / α)) :=
            mul_le_mul_of_nonneg_left hpow_log (by positivity [Real.log_pos one_lt_two])
      _ = C_log * (t n) ^ (η / α) := by dsimp only [C_log]; ring
    rw [hprod]
    exact (mul_le_mul_of_nonneg_left hlog_comb (by positivity)).trans_eq (by dsimp only [C₁]; ring)
  have htn_contra : t n ≤ C₂ * (t n) ^ (α / 2 + η) := by
    have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (hδ_pos n).le) hδ_inv_le hα_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (by linarith [ht_pos n]) _),
      Real.mul_rpow zero_le_two (ht_pos n).le,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (ht_pos n).le _),
      ← Real.rpow_mul (ht_pos n).le, ← Real.rpow_mul (ht_pos n).le, ← Real.rpow_mul zero_le_two,
      Real.inv_rpow (hδ_pos n).le, ← Real.rpow_neg (hδ_pos n).le] at hpow
    have hpow' : (δ n) ^ (-α) ≤ C₁ ^ α * 2 ^ (α / 2) * (t n) ^ (α / 2 + η) := hpow.trans_eq <| by
      rw [Real.rpow_add (ht_pos n), show (1 / 2 : ℝ) * α = α / 2 by ring,
        show (η / α) * α = η by field_simp [hα_pos.ne']]; ring
    exact (htn_le_δ.trans (mul_le_mul_of_nonneg_left hpow' hC_pos.le)).trans_eq
      (by dsimp only [C₂]; ring)
  have htn_pow : (t n) ^ (1 - (α / 2 + η)) ≤ C₂ := by
    have hmul := mul_le_mul_of_nonneg_right htn_contra
      (Real.rpow_nonneg (ht_pos n).le (-(α / 2 + η)))
    rw [mul_assoc, ← Real.rpow_add (ht_pos n), add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    refine hmul.trans_eq' ?_
    conv_lhs => left; rw [← Real.rpow_one (t n)]
    rw [← Real.rpow_add (ht_pos n), sub_eq_add_neg]
  have htn_le_C₂ : t n ≤ C₂ ^ ((1 - (α / 2 + η))⁻¹) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (ht_pos n).le _) htn_pow
      (inv_nonneg.mpr hgap_pos.le)
    rwa [← Real.rpow_mul (ht_pos n).le, mul_inv_cancel₀ hgap_pos.ne', Real.rpow_one] at hpow
  linarith

private lemma greenOp_chi2_holder_tStar_lb {p : ℝ} (hp : 0 < p)
    (yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure) (δ : ℝ) (hδ : 0 < δ)
    (hδ_lt : δ < min (1 / (6 * Real.pi ^ 2)) ((1 / 2) ^ p / (2 * Real.sqrt 2 * Real.pi ^ 2)))
    (hyδ : ‖yδ - 0‖ ≤ δ) (hinit : 2 * δ < ‖greenOp (greenSineLp 0) - yδ‖) :
    ((1 / 2) * (2 * Real.sqrt 2 * Real.pi ^ 2) ^ (-1 / p)) / δ ^ (1 / p) ≤
      (stoppingTimeMSE greenOp (greenSineLp 0) yδ
        isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis greenSingularVal
        greenCovEigenval (fun s ↦ (1 + max s 0) ^ (-p)) 2 δ : ℝ) := by
  let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
  let f : ℝ → ℝ := fun s ↦ (1 + max s 0) ^ (-p)
  let M_f : ℝ := 2 * Real.sqrt 2 * Real.pi ^ 2
  have hMf_pos : 0 < M_f := by positivity [Real.pi_pos]
  obtain ⟨hf_bd, hf_tend, hf_nn, hf_anti, _⟩ := holderNegPow_props hp
  have hf_le := greenOp_mode0_stoppingTimeMSE_f_le hf_bd hf_tend hf_nn hf_anti hδ
    (hδ_lt.trans_le (min_le_left _ _)) hyδ hinit
  set tStar := stoppingTimeMSE greenOp (greenSineLp 0) yδ hβ greenKerPerpBasis greenSingularVal
    greenCovEigenval f 2 δ
  have hf_le' : (1 + (tStar : ℝ)) ^ (-p) ≤ M_f * δ := by
    simpa only [f, max_eq_left tStar.coe_nonneg] using hf_le
  have h1t_ge : (M_f * δ) ^ (-1 / p) ≤ 1 + (tStar : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos (by linarith [tStar.coe_nonneg]) (-p)) hf_le'
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp.le)
    rwa [← Real.rpow_mul (by linarith [tStar.coe_nonneg]),
      show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one] at hpow
  have h1_le_half : 1 ≤ (1 / 2) * (M_f * δ) ^ (-1 / p) := by
    have hδ_le : M_f * δ ≤ (1 / 2) ^ p :=
      (mul_le_mul_of_nonneg_left (hδ_lt.trans_le (min_le_right _ _)).le hMf_pos.le).trans_eq
        (mul_div_cancel₀ _ hMf_pos.ne')
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hMf_pos hδ) hδ_le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp.le)
    have h2 : ((1 / 2 : ℝ) ^ p) ^ (-1 / p) = 2 := by
      rw [← Real.rpow_mul (by norm_num), show p * (-1 / p) = -1 by field_simp [hp.ne'],
        Real.rpow_neg_one]; norm_num
    linarith [h2.symm.trans_le hpow]
  have hc1_eq : (1 / 2) * (M_f * δ) ^ (-1 / p) = ((1 / 2) * M_f ^ (-1 / p)) / δ ^ (1 / p) := by
    rw [Real.mul_rpow hMf_pos.le hδ.le, show (-1 / p : ℝ) = -(1 / p) by ring,
      Real.rpow_neg hδ.le, div_eq_mul_inv]; ring
  linarith

/-- **Literal disproof 4 of Theorem 3(i) for `χ₂` with Hölder source**:
for every `p > 0`, with `x₀ = greenSineLp 0`, `x_dag = 0`, `y = 0`, `τ = 2`, and
`f(s) = (1 + max s 0) ^ (-p)` satisfying all literal hypotheses, `t*₂` overshoots (`≥ c₁ δ^(-1/p)`),
refuting both `(a)` the stopping-time bound `O(δ ^ (-2 / (2p + 1)))` (`yδ = 0`) and `(b)` the MSE
bound `O(δ ^ (4p / (2p + 1)))` (for a noisy perturbation `yδ δ` with `‖yδ δ - 0‖ ≤ δ`). -/
theorem not_literal_thmPosteriori_chi2_holder {p : ℝ} (hp : 0 < p) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure := greenSineLp 0
    let f : ℝ → ℝ := fun s ↦ (1 + max s 0) ^ (-p)
    ∃ ρ > 0, HasSourceCondition greenOp x₀ 0 (holderIndex p) ρ ∧
      IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s > 0, |f s| ≤ holderIndex p s⁻¹) ∧
      greenOp x₀ ≠ 0 ∧
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - 0‖) ∧
      (¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        2 * δ < ‖greenOp x₀ - 0‖ →
        (stoppingTimeMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f 2 δ : ℝ) ≤ C * δ ^ (-2 / (2 * p + 1))) ∧
      (∃ yδ : ℝ → MeasureTheory.Lp ℝ 2 unitIccMeasure,
        (∀ δ > 0, ‖yδ δ - 0‖ ≤ δ) ∧
        (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - yδ δ‖) ∧
        ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
          let tStar := stoppingTimeMSE greenOp x₀ (yδ δ) hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f 2 δ
          ∫ ω, ‖(sarMildSolutionL2 greenOp x₀ (yδ δ) hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P ≤
            C * δ ^ (4 * p / (2 * p + 1))) := by
  intro P hβ x₀ f
  obtain ⟨hρ_pos, hsrc⟩ := hasSourceCondition_greenSineLp_zero (isIndexFunction_holderIndex hp)
  obtain ⟨hf_bd, hf_tend, _, _, hf_idx⟩ := holderNegPow_props hp
  have hx₀_ne : greenOp x₀ ≠ 0 := by
    have hnorm : ‖greenOp x₀‖ = 1 / Real.pi ^ 2 := by
      simpa only [x₀, sub_zero, one_smul, abs_one] using greenOp_mode0_norm 1
    exact norm_pos_iff.mp (hnorm ▸ by positivity [Real.pi_pos])
  let c₁ : ℝ := (1 / 2) * (2 * Real.sqrt 2 * Real.pi ^ 2) ^ (-1 / p)
  let δ_cut : ℝ := min (1 / (6 * Real.pi ^ 2)) ((1 / 2) ^ p / (2 * Real.sqrt 2 * Real.pi ^ 2))
  have hc₁_pos : 0 < c₁ := by positivity [Real.pi_pos]
  have hcut_pos : 0 < δ_cut := by positivity [Real.pi_pos]
  have hgap_pos : 0 < 1 / (p * (2 * p + 1)) := by positivity
  have hgap_mul : (p * (2 * p + 1)) * (1 / (p * (2 * p + 1))) = 1 := by
    field_simp [hp.ne', (by linarith : 2 * p + 1 ≠ 0)]
  obtain ⟨hc₂_pos, hyδ_le, hinit_any, δ_all, hδ_all_pos, hmse_any⟩ :=
    greenOp_chi2_mse_lb_from_tStar_lb (T_f := fun δ ↦ δ ^ (1 / p)) hf_bd hc₁_pos hcut_pos
      (fun _ hδ ↦ Real.rpow_pos_of_pos hδ _)
      ⟨(((greenSingularVal 1) ^ 2 / 2) ^ p), by positivity [greenSingularVal_pos 1],
        fun δ hδ ↦ by
          have hpow := Real.rpow_le_rpow hδ.1.le hδ.2.le (by positivity : 0 ≤ 1 / p)
          rw [← Real.rpow_mul (by positivity [greenSingularVal_pos 1]),
            show p * (1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one] at hpow
          linarith [sq_pos_of_pos (greenSingularVal_pos 1)]⟩
      (greenOp_chi2_holder_tStar_lb hp)
  refine ⟨_, hρ_pos, hsrc, hf_bd, hf_tend, hf_idx, hx₀_ne,
    ⟨1 / (4 * Real.pi ^ 2), by positivity [Real.pi_pos], fun δ hδ ↦
      greenOp_mode0_init_gt (yδ := 0) hδ.2 (by simp [hδ.1.le])⟩, ?_, _, hyδ_le, hinit_any, ?_⟩
  · rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
    let δ : ℝ := min (δ₀ / 2) (min (δ_cut / 2) ((c₁ / (2 * C)) ^ (p * (2 * p + 1))))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hδ_lt_cut : δ < δ_cut :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hcut_pos)
    have hδ_lt_pi : δ < 1 / (4 * Real.pi ^ 2) :=
      hδ_lt_cut.trans_le ((min_le_left _ _).trans
        (one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_gt_three])))
    have hinit : 2 * δ < ‖greenOp x₀ - 0‖ :=
      greenOp_mode0_init_gt (yδ := 0) hδ_lt_pi (by simp [hδ_pos.le])
    have ht_lb := greenOp_chi2_holder_tStar_lb hp 0 δ hδ_pos hδ_lt_cut
      (by simp [hδ_pos.le]) hinit
    have hδ_gap : δ ≤ (c₁ / (2 * C)) ^ (1 / (1 / (p * (2 * p + 1)))) := by
      rw [one_div_one_div]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hcontra : c₁ * δ ^ (-1 / p) ≤ C * δ ^ (-1 / p + 1 / (p * (2 * p + 1))) := by
      have h1 := ht_lb.trans (hrate δ ⟨hδ_pos, hδ_lt_δ₀⟩ hinit)
      rw [div_eq_mul_inv, ← Real.rpow_neg hδ_pos.le, show -(1 / p) = -1 / p by ring] at h1
      exact h1.trans_eq (by congr 2; field_simp [hp.ne']; ring)
    exact rpow_contra_of_le_gap hc₁_pos hC_pos hδ_pos hgap_pos hδ_gap hcontra
  · rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
    let c₂ : ℝ := (1 - Real.exp (-c₁ / 16)) ^ 2
    let δ : ℝ := min (δ_all / 2) (min (δ₀ / 2) ((c₂ / (2 * C)) ^ (p * (2 * p + 1))))
    have hδ_pos : 0 < δ := by positivity
    have hhmse := hmse_any δ ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hδ_all_pos)⟩
    have hrate' := hrate δ ⟨hδ_pos,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos)⟩
    have hδ_gap : δ ≤ (c₂ / (2 * C)) ^ (1 / (1 / (p * (2 * p + 1)))) := by
      rw [one_div_one_div]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hpow : c₂ * δ ^ 2 / δ ^ (1 / p) = c₂ * δ ^ (2 - 1 / p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hδ_pos.le, ← Real.rpow_natCast δ 2, mul_assoc,
        ← Real.rpow_add hδ_pos, sub_eq_add_neg]; norm_num
    exact rpow_contra_of_le_gap hc₂_pos hC_pos hδ_pos hgap_pos hδ_gap
      (((hpow ▸ hhmse).trans hrate').trans_eq (by congr 2; field_simp [hp.ne']; ring))

private lemma greenOp_chi2_concaveLog_tStar_lb {μ : ℝ} (hμ : 0 < μ)
    (yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure) (δ : ℝ) (hδ : 0 < δ)
    (hδ_lt : δ < min (1 / (6 * Real.pi ^ 2)) (min (Real.exp (-1))
      (min (1 / (2 * (2 * Real.sqrt 2 * Real.pi ^ 2)))
        (((μ + 1) ^ (-μ)) / (2 * (2 * Real.sqrt 2 * Real.pi ^ 2))))))
    (hyδ : ‖yδ - 0‖ ≤ δ) (hinit : 2 * δ < ‖greenOp (greenSineLp 0) - yδ‖) :
    1 / Real.exp (-(2 * Real.sqrt 2 * Real.pi ^ 2) ^ (-1 / μ) * δ ^ (-1 / μ)) ≤
      (stoppingTimeMSE greenOp (greenSineLp 0) yδ
        isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis greenSingularVal
        greenCovEigenval (fun s ↦ min 1 (concaveLogIndex μ (max s 1)⁻¹)) 2 δ : ℝ) := by
  let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
  let f : ℝ → ℝ := fun s ↦ min 1 (concaveLogIndex μ (max s 1)⁻¹)
  let M_f : ℝ := 2 * Real.sqrt 2 * Real.pi ^ 2
  have hMf_pos : 0 < M_f := by positivity [Real.pi_pos]
  obtain ⟨hf_bd, hf_tend, hf_nn, hf_anti, _⟩ := concaveLogDec_props hμ
  have hf_le := greenOp_mode0_stoppingTimeMSE_f_le hf_bd hf_tend hf_nn hf_anti hδ
    (hδ_lt.trans_le (min_le_left _ _)) hyδ hinit
  set tStar := stoppingTimeMSE greenOp (greenSineLp 0) yδ hβ greenKerPerpBasis greenSingularVal
    greenCovEigenval f 2 δ
  have hf_le' : min 1 (concaveLogIndex μ (max (tStar : ℝ) 1)⁻¹) ≤ M_f * δ := by
    simpa only [f] using hf_le
  have hMδ_lt1 : M_f * δ < 1 := by
    have h1 :=
      hδ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [(lt_div_iff₀' (by positivity : 0 < 2 * M_f)).mp h1]
  have hMδ_lt_mu : M_f * δ < (μ + 1) ^ (-μ) := by
    have h1 :=
      hδ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(lt_div_iff₀' (by positivity : 0 < 2 * M_f)).mp h1,
      Real.rpow_pos_of_pos (by linarith : 0 < μ + 1) (-μ)]
  have hcon_lt1 : concaveLogIndex μ (max (tStar : ℝ) 1)⁻¹ < 1 := by
    by_contra! h1_le; rw [min_eq_left h1_le] at hf_le'; linarith
  have hcon_lt_mu : concaveLogIndex μ (max (tStar : ℝ) 1)⁻¹ < (μ + 1) ^ (-μ) :=
    (min_eq_right hcon_lt1.le ▸ hf_le').trans_lt hMδ_lt_mu
  have hmem : (max (tStar : ℝ) 1)⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) := by
    refine ⟨inv_pos.mpr (lt_max_of_lt_right zero_lt_one), ?_⟩
    by_contra! hgt
    have hge_mu : (μ + 1) ^ (-μ) ≤ concaveLogIndex μ (max (tStar : ℝ) 1)⁻¹ :=
      (concaveLogIndex_of_gt μ hgt).symm ▸ le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sub_pos.mpr hgt).le)
    linarith
  have hmax_gt : (1 : ℝ) < max (tStar : ℝ) 1 :=
    (Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < μ + 1)).trans_le (by
      have hinv := inv_anti₀ (inv_pos.mpr (lt_max_of_lt_right zero_lt_one)) hmem.2
      rwa [inv_inv, ← Real.exp_neg, show -(-μ - 1) = μ + 1 by ring] at hinv)
  have ht_eq_max : max (tStar : ℝ) 1 = (tStar : ℝ) := by
    by_contra hne; linarith [max_eq_right (le_of_not_ge fun h ↦ hne (max_eq_left h))]
  have hf_val : (Real.log (tStar : ℝ)) ^ (-μ) ≤ M_f * δ := by
    rwa [min_eq_right hcon_lt1.le, concaveLogIndex_of_mem_Ioc μ hmem, one_div, inv_inv,
      ht_eq_max] at hf_le'
  have hlog_pos : 0 < Real.log (tStar : ℝ) := Real.log_pos (ht_eq_max ▸ hmax_gt)
  have hlog_ge : M_f ^ (-1 / μ) * δ ^ (-1 / μ) ≤ Real.log (tStar : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hlog_pos _) hf_val
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hμ.le)
    rwa [← Real.rpow_mul hlog_pos.le, show (-μ) * (-1 / μ) = 1 by field_simp [hμ.ne'],
      Real.rpow_one, Real.mul_rpow hMf_pos.le hδ.le] at hpow
  refine (Real.exp_le_exp.mpr hlog_ge).trans_eq' ?_ |>.trans_eq (by
    rw [Real.exp_log (one_pos.trans (ht_eq_max ▸ hmax_gt))])
  rw [one_div, ← Real.exp_neg]; congr 1; ring

private lemma greenOp_chi2_concaveLog_contra_tStar_ub {μ K e : ℝ} (hμ : 0 < μ) (he : e ≤ 0) :
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let f : ℝ → ℝ := fun s ↦ min 1 (concaveLogIndex μ (max s 1)⁻¹)
    ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      2 * δ < ‖greenOp (greenSineLp 0) - 0‖ →
      (stoppingTimeMSE greenOp (greenSineLp 0) 0 hβ greenKerPerpBasis greenSingularVal
        greenCovEigenval f 2 δ : ℝ) ≤ C * δ ^ (-K) * (Real.log δ⁻¹) ^ e := by
  intro hβ f ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
  let M_f : ℝ := 2 * Real.sqrt 2 * Real.pi ^ 2
  let c₁ : ℝ := M_f ^ (-1 / μ)
  let δ_cut : ℝ := min (1 / (6 * Real.pi ^ 2))
    (min (Real.exp (-1)) (min (1 / (2 * M_f)) (((μ + 1) ^ (-μ)) / (2 * M_f))))
  have hc₁_pos : 0 < c₁ := by positivity [Real.pi_pos]
  have hcut_pos : 0 < δ_cut := by positivity [Real.pi_pos]
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_exp, hstrict⟩ :=
    exists_exp_neg_rpow_gt_mul_rpow (lt_min hcut_pos hδ₀_pos) hc₁_pos hμ hC_pos
  have hδ_lt_cut : δ < δ_cut := hδ_lt.trans_le (min_le_left _ _)
  have hδ_lt_pi : δ < 1 / (4 * Real.pi ^ 2) :=
    hδ_lt_cut.trans_le ((min_le_left _ _).trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_gt_three])))
  have hinit : 2 * δ < ‖greenOp (greenSineLp 0) - 0‖ :=
    greenOp_mode0_init_gt (yδ := 0) hδ_lt_pi (by simp [hδ_pos.le])
  have hrate' := hrate δ ⟨hδ_pos, hδ_lt.trans_le (min_le_right _ _)⟩ hinit
  have ht_lb := greenOp_chi2_concaveLog_tStar_lb hμ 0 δ hδ_pos
    hδ_lt_cut (by simp [hδ_pos.le]) hinit
  have hlog_le1 : (Real.log δ⁻¹) ^ e ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (log_inv_ge_one_of_le_exp hδ_pos hδ_exp) he
  have ht_ub' : (stoppingTimeMSE greenOp (greenSineLp 0) 0 hβ greenKerPerpBasis greenSingularVal
      greenCovEigenval f 2 δ : ℝ) ≤ C * δ ^ (-K) :=
    hrate'.trans (mul_le_of_le_one_right
      (mul_nonneg hC_pos.le (Real.rpow_nonneg hδ_pos.le _)) hlog_le1)
  have hT_inv : 1 / Real.exp (-c₁ * δ ^ (-1 / μ)) = Real.exp (c₁ * δ ^ (-1 / μ)) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  linarith [hT_inv]

/-- **Literal disproof 5 of Theorem 3(ii) for `χ₂` with logarithmic
source**: for every `μ > 0`, with `x₀ = greenSineLp 0`, `x_dag = 0`, `y = 0`, `τ = 2`, and
`f(s) = min 1 (concaveLogIndex μ (max s 1)⁻¹)` satisfying `|f s| ≤ concaveLogIndex μ s⁻¹`,
`t*₂` overshoots (`≥ exp(c₁ δ^(-1/μ))`), refuting BOTH stopping-time bounds (the literal
`o(δ^(-2/(2p+1)) (log δ⁻¹)^(-2/(2p+1)))` for all `p > 0` and the corrected `O(δ⁻² (log δ⁻¹)^(-2μ))`)
and the MSE rate `O((log δ⁻¹)^(-2μ))`. -/
theorem not_literal_thmPosteriori_chi2_concaveLog {μ : ℝ} (hμ : 0 < μ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure := greenSineLp 0
    let f : ℝ → ℝ := fun s ↦ min 1 (concaveLogIndex μ (max s 1)⁻¹)
    ∃ ρ > 0, HasSourceCondition greenOp x₀ 0 (concaveLogIndex μ) ρ ∧
      IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s > 0, |f s| ≤ concaveLogIndex μ s⁻¹) ∧
      greenOp x₀ ≠ 0 ∧
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - 0‖) ∧
      (∀ p : ℝ, 0 < p → ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        2 * δ < ‖greenOp x₀ - 0‖ →
        (stoppingTimeMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f 2 δ : ℝ) ≤
          C * δ ^ (-2 / (2 * p + 1)) * (Real.log δ⁻¹) ^ (-2 / (2 * p + 1))) ∧
      (¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        2 * δ < ‖greenOp x₀ - 0‖ →
        (stoppingTimeMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f 2 δ : ℝ) ≤ C * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ)) ∧
      (∃ yδ : ℝ → MeasureTheory.Lp ℝ 2 unitIccMeasure,
        (∀ δ > 0, ‖yδ δ - 0‖ ≤ δ) ∧
        (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, 2 * δ < ‖greenOp x₀ - yδ δ‖) ∧
        ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
          let tStar := stoppingTimeMSE greenOp x₀ (yδ δ) hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f 2 δ
          ∫ ω, ‖(sarMildSolutionL2 greenOp x₀ (yδ δ) hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P ≤
            C * (Real.log δ⁻¹) ^ (-2 * μ)) := by
  intro P hβ x₀ f
  obtain ⟨hρ_pos, hsrc⟩ := hasSourceCondition_greenSineLp_zero (isIndexFunction_concaveLogIndex hμ)
  obtain ⟨hf_bd, hf_tend, _, _, hf_idx⟩ := concaveLogDec_props hμ
  have hx₀_ne : greenOp x₀ ≠ 0 := by
    have hnorm : ‖greenOp x₀‖ = 1 / Real.pi ^ 2 := by
      simpa only [x₀, sub_zero, one_smul, abs_one] using greenOp_mode0_norm 1
    exact norm_pos_iff.mp (hnorm ▸ by positivity [Real.pi_pos])
  let M_f : ℝ := 2 * Real.sqrt 2 * Real.pi ^ 2
  let c₁ : ℝ := M_f ^ (-1 / μ)
  let δ_cut : ℝ := min (1 / (6 * Real.pi ^ 2))
    (min (Real.exp (-1)) (min (1 / (2 * M_f)) (((μ + 1) ^ (-μ)) / (2 * M_f))))
  have hc₁_pos : 0 < c₁ := by positivity [Real.pi_pos]
  let T_f : ℝ → ℝ := fun δ ↦ Real.exp (-c₁ * δ ^ (-1 / μ))
  have hTf_cut : ∃ δ_lam > 0, ∀ δ ∈ Set.Ioo 0 δ_lam, T_f δ < (greenSingularVal 1) ^ 2 := by
    have hlam1_lt1 : (greenSingularVal 1) ^ 2 < 1 := by
      rw [greenSingularVal_apply]; push_cast
      have h1 : (1 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [div_pow, one_pow, div_lt_one (sq_pos_of_pos (by positivity))]; nlinarith
    let B := -Real.log ((greenSingularVal 1) ^ 2 / 2) / c₁
    have hB_pos : 0 < B := div_pos (neg_pos.mpr (Real.log_neg
      (by positivity [greenSingularVal_pos 1]) (by linarith))) hc₁_pos
    refine ⟨B ^ (-μ), Real.rpow_pos_of_pos hB_pos _, fun δ hδ ↦ ?_⟩
    have hpow : B ≤ δ ^ (-1 / μ) :=
      (Real.rpow_le_rpow_of_nonpos hδ.1 hδ.2.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hμ.le)).trans_eq' (by
          rw [← Real.rpow_mul hB_pos.le, show (-μ) * (-1 / μ) = 1 by field_simp [hμ.ne'],
            Real.rpow_one])
    have hlog_le : -c₁ * δ ^ (-1 / μ) ≤ Real.log ((greenSingularVal 1) ^ 2 / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpow hc₁_pos.le
      have h2 : -Real.log ((greenSingularVal 1) ^ 2 / 2) = c₁ * B := by
        dsimp only [B]; field_simp [hc₁_pos.ne']
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity [greenSingularVal_pos 1])] at hexp
    linarith [sq_pos_of_pos (greenSingularVal_pos 1)]
  obtain ⟨hc₂_pos, hyδ_le, hinit_any, δ_all, hδ_all_pos, hmse_any⟩ :=
    greenOp_chi2_mse_lb_from_tStar_lb (T_f := T_f) hf_bd zero_lt_one
      (by positivity [Real.pi_pos] : 0 < δ_cut) (fun _ _ ↦ Real.exp_pos _) hTf_cut
      (greenOp_chi2_concaveLog_tStar_lb hμ)
  have hT_inv : ∀ δ : ℝ, 1 / T_f δ = Real.exp (c₁ * δ ^ (-1 / μ)) := fun δ ↦ by
    dsimp only [T_f]; rw [one_div, ← Real.exp_neg]; congr 1; ring
  refine ⟨_, hρ_pos, hsrc, hf_bd, hf_tend, hf_idx, hx₀_ne,
    ⟨1 / (4 * Real.pi ^ 2), by positivity [Real.pi_pos], fun δ hδ ↦
      greenOp_mode0_init_gt (yδ := 0) hδ.2 (by simp [hδ.1.le])⟩, ?_, ?_, _, hyδ_le, hinit_any, ?_⟩
  · intro p hp_pos ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
    refine greenOp_chi2_concaveLog_contra_tStar_ub hμ (K := 2 / (2 * p + 1))
      (e := -2 / (2 * p + 1)) (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      ⟨C, hC_pos, δ₀, hδ₀_pos, fun δ hδ hinit ↦ ?_⟩
    exact (hrate δ hδ hinit).trans_eq
      (by rw [show (-2 : ℝ) / (2 * p + 1) = -(2 / (2 * p + 1)) by ring])
  · exact greenOp_chi2_concaveLog_contra_tStar_ub hμ (K := 2) (e := -2 * μ) (by linarith)
  · rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
    let c₂ : ℝ := (1 - Real.exp (-1 / 16 : ℝ)) ^ 2
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_exp, hstrict⟩ := exists_exp_neg_rpow_gt_mul_rpow
      (lt_min hδ_all_pos hδ₀_pos) hc₁_pos hμ (div_pos hC_pos hc₂_pos)
    have hhmse := hmse_any δ ⟨hδ_pos, hδ_lt.trans_le (min_le_left _ _)⟩
    have hrate' := hrate δ ⟨hδ_pos, hδ_lt.trans_le (min_le_right _ _)⟩
    have hmse_ub' : C * (Real.log δ⁻¹) ^ (-2 * μ) ≤ C :=
      mul_le_of_le_one_right hC_pos.le
        (Real.rpow_le_one_of_one_le_of_nonpos
          (log_inv_ge_one_of_le_exp hδ_pos hδ_exp) (by linarith))
    have hC_lt : C < c₂ * δ ^ 2 * Real.exp (c₁ * δ ^ (-1 / μ)) := by
      have hcancel : δ ^ (-2 : ℝ) * δ ^ (2 : ℕ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hδ_pos]; norm_num
      have h1 : (C / c₂ * δ ^ (-2 : ℝ)) * (c₂ * δ ^ 2) = C := by
        calc _ = (C / c₂) * c₂ * (δ ^ (-2 : ℝ) * δ ^ (2 : ℕ)) := by ring
          _ = C := by rw [div_mul_cancel₀ _ hc₂_pos.ne', hcancel, mul_one]
      exact (h1.symm.trans_lt (mul_lt_mul_of_pos_right hstrict (by positivity))).trans_eq (by ring)
    have heq : c₂ * δ ^ 2 / T_f δ = c₂ * δ ^ 2 * Real.exp (c₁ * δ ^ (-1 / μ)) := by
      rw [div_eq_mul_inv, ← one_div, hT_inv]
    linarith [heq ▸ hhmse]

end GreenTheoremThreeRefutations

end Papers.arxiv_2201_09411
