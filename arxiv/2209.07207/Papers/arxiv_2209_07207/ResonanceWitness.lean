module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.MainConvergence

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Zero-Energy Resonance Construction, Joint Non-Vacuity Witnesses, and Errata Counterexamples

Concrete joint non-vacuity witnesses on `R3` / `L2R3` (including an elementary
Jentzsch–Perron–Frobenius positive-kernel construction of a potential with a simple zero-energy
resonance) and public counterexample/witness theorems for the source discrepancies documented in
`README.md#formalization-notes`, under standard Lean axioms:

* `exists_admissibleHartreePotential_pos`: strictly positive radial Schwartz Gaussian witness for
  `IsAdmissibleHartreePotential`.
* `exists_isScalingDistortion_slope_pos`: smooth scaling distortion `η(s) = 1 + s - s²` with
  `distortionSlope0 η = 1`.
* `exists_zeroEnergyResonance_potential` and `exists_thm_main1_part_ii_witness`: explicit negative
  step-well potential `V = -μ₀⁻¹ 1_{B(0, 1)} ∈ ℛ` with `(1 + ‖·‖) V ∈ L¹(ℝ³)`, simple zero-energy
  resonance `φ₀`, `⟪φ₀, sign(V) φ₀⟫_ℂ = -1`, and `resonanceScatteringParam η V φ₀ < 0`.
* `errata_appB_boundState_radicand_neg`, `errata_eq_psiL2locnotL2_sign`, and
  `errata_prop3_5_ii_complex_phase_sq`: public witness theorems for `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology TauCeti.ProjValMeasure
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace LinearPMap NNReal Real
  SchwartzMap

/-! ### Section 1: Joint Non-Vacuity Witnesses (Including Simple Zero-Energy Resonance) -/

/-- Non-trivial smooth strictly positive radial Gaussian witness for
`IsAdmissibleHartreePotential`. -/
theorem exists_admissibleHartreePotential_pos :
    ∃ w : R3 → ℝ, IsAdmissibleHartreePotential w ∧ (∀ x : R3, 0 < w x) ∧
      ¬ (w =ᵐ[MeasureTheory.volume] 0) := by
  let g_c : 𝓢(R3, ℂ) := SchwartzMap.gaussian (b := 1) (by simp)
  let g : 𝓢(R3, ℝ) := g_c.postcompCLM Complex.reCLM
  have hg_val (x : R3) : g x = Real.exp (-‖x‖ ^ 2) := by
    change Complex.reCLM (SchwartzMap.gaussian (b := 1) (by simp) x) = _
    rw [Complex.reCLM_apply, SchwartzMap.gaussian_apply]
    have hexp : (-1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hg_pos (x : R3) : 0 < g x := by rw [hg_val]; exact Real.exp_pos _
  have hg_even (x : R3) : g (-x) = g x := by rw [hg_val, hg_val, norm_neg]
  have hmem_v : MemLp (g : R3 → ℝ) 3
      ((MeasureTheory.volume : MeasureTheory.Measure R3).restrict
        (⊤ : TopologicalSpace.Opens R3)) := by rw [restrict_top_volume_r3]; exact g.memLp 3
  have hdf : MemLp (fderiv ℝ (g : R3 → ℝ)) 3
      ((MeasureTheory.volume : MeasureTheory.Measure R3).restrict
        (⊤ : TopologicalSpace.Opens R3)) := by
    rw [restrict_top_volume_r3]
    exact ((SchwartzMap.fderivCLM ℝ R3 ℝ g).memLp 3 (μ := MeasureTheory.volume)).ae_eq
      (ae_of_all _ fun _ ↦ rfl)
  have hw_fderiv : TauCeti.HasWeakFDerivOn MeasureTheory.volume (⊤ : TopologicalSpace.Opens R3)
      (g : R3 → ℝ) (fderiv ℝ (g : R3 → ℝ)) :=
    ((g.smooth 1).locallyLipschitz.locallyLipschitzOn
      (s := ((⊤ : TopologicalSpace.Opens R3) : Set R3))).hasWeakFDerivOn_fderiv
        (μ := MeasureTheory.volume)
  obtain ⟨W, hW_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmem_v hdf hw_fderiv
  have hg_ne0 : ¬ ((g : R3 → ℝ) =ᵐ[MeasureTheory.volume] 0) := by
    intro h0
    have h1 := (Continuous.ae_eq_iff_eq MeasureTheory.volume g.continuous
      (continuous_const (y := (0 : ℝ)))).mp h0
    have h00 := congrFun h1 0
    rw [hg_val 0, norm_zero] at h00
    norm_num at h00
  exact ⟨g, (isAdmissibleHartreePotential_iff _).mpr
    ⟨g.memLp ∞, ⟨W, ae_of_ae_restrict_top hW_val⟩, hg_even⟩, hg_pos, hg_ne0⟩

/-- Smooth scaling distortion `η(s) = 1 + s(1 - s)` with `η(0) = η(1) = 1` and strictly positive
right-hand slope `distortionSlope0 η = 1` (producing `\alpha < 0` in Theorem 2.3(ii)). -/
theorem exists_isScalingDistortion_slope_pos :
    ∃ η : ℝ → ℝ, IsScalingDistortion η ∧ distortionSlope0 η = 1 := by
  let η (s : ℝ) : ℝ := 1 + s - s ^ 2
  have hη : IsScalingDistortion η := (isScalingDistortion_iff η).mpr
    ⟨by dsimp [η]; fun_prop, fun s hs ↦ by dsimp [η]; nlinarith [hs.1, hs.2],
      by norm_num [η], by norm_num [η]⟩
  have hd : HasDerivAt η 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝 0) (𝓝 ((1 : ℝ) - 0)) :=
      ((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto 0
    rw [sub_zero] at hlim0
    have hlim : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[≠] 0) (𝓝 1) :=
      hlim0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    dsimp only [η, smul_eq_mul]
    have hsub : 1 + (0 + t) - (0 + t) ^ 2 - (1 + 0 - 0 ^ 2) = t * (1 - t) := by ring
    rw [hsub, inv_mul_cancel_left₀ ht]
  have hint : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact Set.nonempty_Ioo.mpr zero_lt_one
  have huniq := uniqueDiffWithinAt_convex (convex_Icc (0 : ℝ) 1) hint
    (subset_closure (Set.left_mem_Icc.mpr zero_le_one))
  have hdw : distortionSlope0 η = 1 := by
    rw [distortionSlope0_def]
    exact (hd.hasDerivWithinAt (s := Set.Icc 0 1)).derivWithin huniq
  exact ⟨η, hη, hdw⟩

private theorem integrable_diag_boundedBorel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : TauCeti.ProjValMeasure ℝ E) (f : TauCeti.BoundedBorelFunction ℝ) (u : E) :
    Integrable (fun x : ℝ ↦ f x) (P.diag u) :=
  .of_bound f.measurable.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

private theorem compact_selfAdjoint_top_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (hK_sa : IsSelfAdjoint K) (hK_comp : IsCompactOperator K)
    {e : E} (he_pos : 0 < (⟪e, K e⟫_ℂ).re) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧
      (∀ u : E, (⟪u, K u⟫_ℂ).re ≤ μ₀ * ‖u‖ ^ 2) ∧
      (∀ w : E, μ₀ * ‖w‖ ^ 2 ≤ (⟪w, K w⟫_ℂ).re → K w = (μ₀ : ℂ) • w) ∧
      ∃ ψ₀ : E, ψ₀ ≠ 0 ∧ K ψ₀ = (μ₀ : ℂ) • ψ₀ := by
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, map_zero, inner_zero_left, Complex.zero_re] at he_pos; linarith
  have : Nontrivial E := ⟨⟨e, 0, he_ne⟩⟩
  have hne_sp : (spectrum ℂ K).Nonempty := spectrum.nonempty K
  have hcomp_re : IsCompact (Complex.re '' spectrum ℂ K) :=
    (spectrum.isCompact K).image Complex.continuous_re
  set μ₀ : ℝ := sSup (Complex.re '' spectrum ℂ K)
  have hmem_re : μ₀ ∈ Complex.re '' spectrum ℂ K := hcomp_re.sSup_mem (hne_sp.image _)
  obtain ⟨z₀, hz₀_sp, hz₀_re⟩ := hmem_re
  have hz₀_eq : z₀ = (μ₀ : ℂ) := by
    have h := hK_sa.mem_spectrum_eq_re hz₀_sp
    rwa [hz₀_re] at h
  have hμ₀_sp : (μ₀ : ℂ) ∈ spectrum ℂ K := hz₀_eq ▸ hz₀_sp
  set P := K.realSpectralPVM hK_sa
  let S_Icc : Set ℝ := Set.Icc (-‖K‖) μ₀
  have hspec_in (z : spectrum ℂ K) : (z : ℂ).re ∈ S_Icc := by
    refine ⟨?_, le_csSup hcomp_re.bddAbove ⟨(z : ℂ), z.2, rfl⟩⟩
    have hn : ‖(z : ℂ)‖ ≤ ‖K‖ := spectrum.norm_le_norm_of_mem z.2
    linarith [neg_abs_le (z : ℂ).re, Complex.abs_re_le_norm (z : ℂ)]
  let M_bd : ℝ := max (|(-‖K‖)| + |μ₀|) 0 + |μ₀|
  have hM_nn : 0 ≤ M_bd := by positivity
  let gDiff : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction
      (S_Icc.indicator fun t : ℝ ↦ ((μ₀ - t : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).measurable.indicator
        measurableSet_Icc)
      ⟨M_bd, hM_nn, fun t ↦ by
        by_cases ht : t ∈ S_Icc
        · simp only [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
          have ht' : -‖K‖ ≤ t ∧ t ≤ μ₀ := ht
          have h1 : |t| ≤ |(-‖K‖)| + |μ₀| := by
            rw [abs_le]
            exact ⟨by linarith [ht'.1, le_abs_self (-‖K‖), neg_abs_le (-‖K‖), abs_nonneg μ₀],
              by linarith [ht'.2, le_abs_self μ₀, abs_nonneg (-‖K‖)]⟩
          dsimp [M_bd]
          linarith [abs_sub μ₀ t, le_max_left (|(-‖K‖)| + |μ₀|) 0]
        · simp [ht, hM_nn]⟩
  have hgDiff_int : P.integral gDiff = (μ₀ : ℂ) • 1 - K := by
    have := hK_sa.isStarNormal
    let gId : TauCeti.BoundedBorelFunction ℝ :=
      TauCeti.BoundedBorelFunction.ofFunction
        (S_Icc.indicator fun t : ℝ ↦ (t : ℂ))
        (Complex.continuous_ofReal.measurable.indicator measurableSet_Icc)
        ⟨|(-‖K‖)| + |μ₀|, by positivity, fun t ↦ by
          by_cases ht : t ∈ S_Icc
          · simp only [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs, abs_le]
            have ht' : -‖K‖ ≤ t ∧ t ≤ μ₀ := ht
            exact ⟨by linarith [ht'.1, le_abs_self (-‖K‖), neg_abs_le (-‖K‖), abs_nonneg μ₀],
              by linarith [ht'.2, le_abs_self μ₀, abs_nonneg (-‖K‖)]⟩
          · simp only [Set.indicator_of_notMem ht, norm_zero]; positivity⟩
    have hgId : P.integral gId = K := by
      rw [K.integral_realSpectralPVM hK_sa gId]
      have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
          (fun z : spectrum ℂ K ↦ (z : ℂ).re)
          (Complex.continuous_re.measurable.comp measurable_subtype_coe) gId =
          TauCeti.BoundedBorelFunction.ofContinuousMap
            ((ContinuousMap.id ℂ).restrict (spectrum ℂ K)) := by
        ext z
        rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
          TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply, TauCeti.BoundedBorelFunction.ofFunction_apply]
        simpa only [Set.indicator_of_mem (hspec_in z)] using (hK_sa.mem_spectrum_eq_re z.2).symm
      rw [hcomp, K.borelCalculus_restrict_id]
    let gInd := TauCeti.BoundedBorelFunction.ofFunction
      (S_Icc.indicator fun _ : ℝ ↦ (1 : ℂ))
      (measurable_const.indicator measurableSet_Icc)
      ⟨1, zero_le_one, fun t ↦ by by_cases ht : t ∈ S_Icc <;> simp [ht]⟩
    have hsum : gDiff + gId = (μ₀ : ℂ) • gInd := by
      ext t
      simp only [TauCeti.BoundedBorelFunction.add_apply, TauCeti.BoundedBorelFunction.smul_apply,
        gDiff, gId, gInd, TauCeti.BoundedBorelFunction.ofFunction_apply]
      by_cases ht : t ∈ S_Icc
      · simp only [Set.indicator_of_mem ht, mul_one]; push_cast; ring
      · simp [ht]
    have hgInd : P.integral gInd = 1 := by
      rw [K.integral_realSpectralPVM hK_sa gInd]
      have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
          (fun z : spectrum ℂ K ↦ (z : ℂ).re)
          (Complex.continuous_re.measurable.comp measurable_subtype_coe) gInd = 1 := by
        ext z
        rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
          TauCeti.BoundedBorelFunction.one_apply, TauCeti.BoundedBorelFunction.ofFunction_apply,
          Set.indicator_of_mem (hspec_in z)]
      rw [hcomp, map_one]
    have hint_sum := congrArg P.integral hsum
    rw [map_add, map_smul, hgId, hgInd] at hint_sum
    exact eq_sub_of_add_eq hint_sum
  set M_op : E →L[ℂ] E := (μ₀ : ℂ) • 1 - K
  have hM_sa : IsSelfAdjoint M_op := by
    simp [M_op, IsSelfAdjoint, star_sub, star_smul, hK_sa.star_eq]
  have hM_nn_form (u : E) : 0 ≤ (⟪u, M_op u⟫_ℂ).re := by
    have heq := P.integral_diag_eq_inner_integral gDiff u
    rw [hgDiff_int] at heq
    rw [← heq, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (integrable_diag_boundedBorel P gDiff u)]
    refine integral_nonneg fun t ↦ ?_
    dsimp only [Pi.zero_apply, Function.comp_apply]
    simp only [Complex.reCLM_apply, gDiff, TauCeti.BoundedBorelFunction.ofFunction_apply]
    by_cases ht : t ∈ S_Icc
    · have ht' : -‖K‖ ≤ t ∧ t ≤ μ₀ := ht
      simp only [Set.indicator_of_mem ht, Complex.ofReal_re]; linarith [ht'.2]
    · simp [ht]
  have hupper (u : E) : (⟪u, K u⟫_ℂ).re ≤ μ₀ * ‖u‖ ^ 2 := by
    have h0 := hM_nn_form u
    dsimp only [M_op] at h0
    rw [sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← RCLike.re_to_complex (x := ⟪u, u⟫_ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at h0
    linarith
  have hμ₀_pos : 0 < μ₀ := by
    have hle := hupper e
    have he_sq : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he_ne)
    by_contra hnp; push Not at hnp
    nlinarith
  have heq_eig (w : E) (hw : μ₀ * ‖w‖ ^ 2 ≤ (⟪w, K w⟫_ℂ).re) : K w = (μ₀ : ℂ) • w := by
    have hMw0 : (⟪w, M_op w⟫_ℂ).re = 0 := by
      have h1 := hM_nn_form w
      have h2 : (⟪w, M_op w⟫_ℂ).re ≤ 0 := by
        dsimp only [M_op]
        rw [sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ← RCLike.re_to_complex (x := ⟪w, w⟫_ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]
        linarith
      linarith
    have hsymM := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM_sa
    set v := M_op w
    have hquad (t : ℝ) : 0 ≤ (⟪v, M_op v⟫_ℂ).re + 2 * t * ‖v‖ ^ 2 := by
      have h0 := hM_nn_form (v + (t : ℂ) • w)
      have hvw : ⟪v, M_op w⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
      have hwv : ⟪w, M_op v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := (hsymM w v).symm.trans hvw
      have hexp : ⟪v + (t : ℂ) • w, M_op (v + (t : ℂ) • w)⟫_ℂ =
          ⟪v, M_op v⟫_ℂ + ((2 * t * ‖v‖ ^ 2 : ℝ) : ℂ) +
            ((t ^ 2 : ℝ) : ℂ) * ⟪w, M_op w⟫_ℂ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, hvw, hwv]
        push_cast; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hMw0, mul_zero, add_zero] at h0
      exact h0
    have hv0 : v = 0 := by
      by_contra hne
      have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have ht := hquad (-(((⟪v, M_op v⟫_ℂ).re + 1) / (2 * ‖v‖ ^ 2)))
      have hmul : 2 * (-(((⟪v, M_op v⟫_ℂ).re + 1) / (2 * ‖v‖ ^ 2))) * ‖v‖ ^ 2 =
          -((⟪v, M_op v⟫_ℂ).re + 1) := by field_simp [hpos.ne']
      linarith
    dsimp only [v, M_op] at hv0
    rw [sub_apply, _root_.smul_apply, one_apply_eq_self, sub_eq_zero] at hv0
    exact hv0.symm
  rcases hK_comp.hasEigenvalue_or_mem_resolventSet (Complex.ofReal_ne_zero.mpr hμ₀_pos.ne')
    with heig | hres
  · rw [Module.End.hasEigenvalue_iff] at heig
    obtain ⟨ψ₀, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff] at hψ_mem
    exact ⟨μ₀, hμ₀_pos, hupper, heq_eig, ψ₀, hψ_ne, hψ_mem⟩
  · exact False.elim (hμ₀_sp hres)

private abbrev unitBallSet : Set R3 := Metric.ball (0 : R3) 1

private theorem volume_real_unitBallSet_pos :
    0 < (MeasureTheory.volume : MeasureTheory.Measure R3).real unitBallSet := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  positivity

private def unitBallPot : R3 → ℝ := unitBallSet.indicator fun _ ↦ 1

private theorem integrable_unitBallPot : Integrable unitBallPot MeasureTheory.volume :=
  (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (hs := measure_ball_lt_top.ne))

private theorem memLp_three_halves_unitBallPot :
    MemLp unitBallPot (ENNReal.ofReal (3 / 2)) MeasureTheory.volume := by
  rw [← integrable_norm_rpow_iff integrable_unitBallPot.aestronglyMeasurable (by positivity)
    ENNReal.ofReal_ne_top]
  refine integrable_unitBallPot.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [unitBallPot]; rw [ENNReal.toReal_ofReal (by positivity)]
  by_cases hx : x ∈ unitBallSet
  · simp [hx]
  · simp [hx, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

private theorem memRealRollnik_unitBallPot : MemRealRollnik unitBallPot :=
  memRealRollnik_of_memLp_three_halves memLp_three_halves_unitBallPot

private theorem potSqrt_unitBallPot (x : R3) :
    potSqrt unitBallPot x = unitBallSet.indicator (fun _ ↦ (1 : ℝ)) x := by
  dsimp only [unitBallPot]; rw [potSqrt_apply]
  by_cases hx : x ∈ unitBallSet <;> simp [hx]

private def unitBallBSOp : L2R3 →L[ℂ] L2R3 :=
  posBirmanSchwingerOp unitBallPot memRealRollnik_unitBallPot 0 le_rfl

private def unitBallL2 : L2R3 :=
  indicatorConstLp 2 (s := unitBallSet) measurableSet_ball
    (measure_ball_lt_top (x := (0 : R3)) (r := 1)).ne (1 : ℂ)

private theorem coeFn_unitBallL2 :
    (unitBallL2 : R3 → ℂ) =ᵐ[MeasureTheory.volume] unitBallSet.indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

private def absLpL2 (f : L2R3) : L2R3 :=
  (Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm).toLp _

private theorem norm_absLpL2 (f : L2R3) : ‖absLpL2 f‖ = ‖f‖ := by
  have hsq : ‖absLpL2 f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [absLpL2, MeasureTheory.MemLp.norm_toLp_sq, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      RCLike.re_to_complex, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply]
    rw [Complex.norm_real, norm_norm, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def reLpL2 (f : L2R3) : L2R3 :=
  (Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (Lp.memLp f))).toLp _

private theorem integrable_unitBallKernel_mul (f : L2R3) (x : R3) :
    Integrable (fun y : R3 ↦ posBirmanSchwingerKernel unitBallPot 0 x y * (f : R3 → ℂ) y)
      MeasureTheory.volume := by
  let k_x (y : R3) : ℂ := posBirmanSchwingerKernel unitBallPot 0 x y
  have hkx_l2 : MemLp k_x 2 MeasureTheory.volume := by
    have hm_n : Measurable (fun y : R3 ↦ ‖x - y‖) :=
      (continuous_const.sub continuous_id).norm.measurable
    have hm_re : Measurable (fun y : R3 ↦ potSqrt unitBallPot x *
        (Real.exp (-Real.sqrt 0 * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
        potSqrt unitBallPot y) := by
      refine (measurable_const.mul ?_).mul ?_
      · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hm_n)).div
          (measurable_const.mul hm_n)
      · rw [funext potSqrt_unitBallPot]
        exact (measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_ball (x := (0 : R3)) (ε := 1))
    have hm_k : Measurable k_x := by
      have hk_eq : k_x = Complex.ofReal ∘ fun y : R3 ↦ potSqrt unitBallPot x *
          (Real.exp (-Real.sqrt 0 * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
          potSqrt unitBallPot y := by
        ext y; exact posBirmanSchwingerKernel_apply unitBallPot 0 x y
      rw [hk_eq]
      exact Complex.continuous_ofReal.measurable.comp hm_re
    rw [← integrable_norm_rpow_iff hm_k.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    obtain ⟨hg1_int, _⟩ := integrable_inv_norm_sq_ball (by norm_num : (0 : ℝ) < 2)
    refine (hg1_int.comp_sub_left x).mono'
      ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable
        hm_k.aestronglyMeasurable.norm) (ae_of_all _ fun y ↦ ?_)
    dsimp only [k_x]
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      posBirmanSchwingerKernel_apply, potSqrt_unitBallPot x, potSqrt_unitBallPot y, Real.sqrt_zero,
      neg_zero, zero_mul, Real.exp_zero, Complex.norm_real, Real.norm_eq_abs]
    by_cases hxy : x ∈ unitBallSet ∧ y ∈ unitBallSet
    · rw [Set.indicator_of_mem hxy.1, Set.indicator_of_mem hxy.2, one_mul, mul_one,
        abs_of_nonneg (by positivity)]
      have hd_lt : ‖x - y‖ < 2 := by
        rw [mem_ball_zero_iff, mem_ball_zero_iff] at hxy
        exact (norm_sub_le x y).trans_lt (by linarith [hxy.1, hxy.2])
      simp only [hd_lt, ↓reduceIte]
      rw [one_div, mul_inv, mul_pow]
      have h4p : ((4 * Real.pi)⁻¹) ^ 2 ≤ 1 := by
        have h1 : (4 * Real.pi)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
        nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
      nlinarith [sq_nonneg ‖x - y‖⁻¹]
    · have hzero : unitBallSet.indicator (fun _ ↦ (1 : ℝ)) x * (1 / (4 * Real.pi * ‖x - y‖)) *
          unitBallSet.indicator (fun _ ↦ (1 : ℝ)) y = 0 := by
        by_cases hx : x ∈ unitBallSet
        · have hy : y ∉ unitBallSet := fun hy ↦ hxy ⟨hx, hy⟩
          simp [Set.indicator_of_notMem hy]
        · simp [Set.indicator_of_notMem hx]
      rw [hzero, abs_zero, zero_pow two_ne_zero]
      split_ifs <;> positivity
  refine (L2.integrable_inner (hkx_l2.toLp k_x) f).congr ?_
  filter_upwards [hkx_l2.coeFn_toLp] with y hy
  rw [RCLike.inner_apply, hy]
  dsimp only [k_x]; rw [posBirmanSchwingerKernel_apply, Complex.conj_ofReal, mul_comm]

private theorem re_inner_unitBallBSOp_pos : 0 < (⟪unitBallL2, unitBallBSOp unitBallL2⟫_ℂ).re := by
  have hvol_pos := volume_real_unitBallSet_pos
  have hB₁_fin : MeasureTheory.volume unitBallSet ≠ ∞ := measure_ball_lt_top.ne
  rw [L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner unitBallL2 (unitBallBSOp unitBallL2))]
  have hpt : ∀ᵐ x : R3 ∂MeasureTheory.volume,
      unitBallSet.indicator (fun _ ↦ (8 * Real.pi)⁻¹ *
        (MeasureTheory.volume : MeasureTheory.Measure R3).real unitBallSet) x ≤
      Complex.reCLM (⟪(unitBallL2 : R3 → ℂ) x, (unitBallBSOp unitBallL2 : R3 → ℂ) x⟫_ℂ) := by
    filter_upwards [coeFn_unitBallL2, MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
      (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) unitBallL2]
      with x hex hKx
    dsimp only [Complex.reCLM_apply]; rw [hex]
    by_cases hx : x ∈ unitBallSet
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, RCLike.inner_apply, map_one, mul_one,
        unitBallBSOp, posBirmanSchwingerOp_def, hKx, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (integrable_unitBallKernel_mul unitBallL2 x)]
      have hne_x : ∀ᵐ y : R3 ∂MeasureTheory.volume, y ≠ x := by
        change ({x} : Set R3)ᶜ ∈ ae MeasureTheory.volume
        rw [MeasureTheory.mem_ae_iff, compl_compl]; exact measure_singleton x
      have hlow_y : ∀ᵐ y : R3 ∂MeasureTheory.volume,
          unitBallSet.indicator (fun _ ↦ (8 * Real.pi)⁻¹) y ≤
            Complex.reCLM (posBirmanSchwingerKernel unitBallPot 0 x y *
              (unitBallL2 : R3 → ℂ) y) := by
        filter_upwards [coeFn_unitBallL2, hne_x] with y hey hyx
        dsimp only [Complex.reCLM_apply]; rw [hey]
        by_cases hy : y ∈ unitBallSet
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one,
            posBirmanSchwingerKernel_apply, potSqrt_unitBallPot x, potSqrt_unitBallPot y,
            Set.indicator_of_mem hx, Set.indicator_of_mem hy, Real.sqrt_zero, neg_zero, zero_mul,
            Real.exp_zero, one_mul, mul_one, Complex.ofReal_re, one_div]
          have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hyx)
          have hxy_lt : ‖x - y‖ < 2 := by
            rw [mem_ball_zero_iff] at hx hy
            exact (norm_sub_le x y).trans_lt (by linarith)
          exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, hxy_lt])
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, Complex.zero_re]
      have hind_int : Integrable (unitBallSet.indicator fun _ : R3 ↦ (8 * Real.pi)⁻¹)
          MeasureTheory.volume :=
        (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const (hs := hB₁_fin))
      have hle_i := integral_mono_ae hind_int
        (Complex.reCLM.integrable_comp (integrable_unitBallKernel_mul unitBallL2 x)) hlow_y
      rwa [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm] at hle_i
    · simp [Set.indicator_of_notMem hx]
  have hind_int2 : Integrable (unitBallSet.indicator fun _ : R3 ↦ (8 * Real.pi)⁻¹ *
      (MeasureTheory.volume : MeasureTheory.Measure R3).real unitBallSet) MeasureTheory.volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const (hs := hB₁_fin))
  have hle := integral_mono_ae hind_int2
    (Complex.reCLM.integrable_comp
      (L2.integrable_inner unitBallL2 (unitBallBSOp unitBallL2))) hpt
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at hle
  exact lt_of_lt_of_le (by positivity) hle

private theorem unitBallBSOp_jentzsch {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀)
    (hK_eq_eig : ∀ w : L2R3, μ₀ * ‖w‖ ^ 2 ≤ (⟪w, unitBallBSOp w⟫_ℂ).re →
      unitBallBSOp w = (μ₀ : ℂ) • w)
    {f : L2R3} (hf_ne : f ≠ 0) (hf_eig : unitBallBSOp f = (μ₀ : ℂ) • f) :
    unitBallBSOp (absLpL2 f) = (μ₀ : ℂ) • absLpL2 f ∧
      (∀ᵐ x : R3 ∂MeasureTheory.volume, x ∉ unitBallSet → (f : R3 → ℂ) x = 0) ∧
      (∀ᵐ x : R3 ∂MeasureTheory.volume, x ∈ unitBallSet → 0 < ‖(f : R3 → ℂ) x‖) := by
  have hf_out : ∀ᵐ x : R3 ∂MeasureTheory.volume, x ∉ unitBallSet → (f : R3 → ℂ) x = 0 := by
    have heq_ae : ((μ₀ : ℂ) • f : L2R3) =ᶠ[ae MeasureTheory.volume] (unitBallBSOp f : L2R3) :=
      hf_eig.symm ▸ Filter.EventuallyEq.rfl
    filter_upwards [heq_ae, Lp.coeFn_smul (μ₀ : ℂ) f,
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) f]
      with x hx hsm hKx hx_out
    rw [hsm, Pi.smul_apply, unitBallBSOp, posBirmanSchwingerOp_def, hKx] at hx
    have h0 : (∫ y : R3, posBirmanSchwingerKernel unitBallPot 0 x y * (f : R3 → ℂ) y) = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by
        dsimp only [Pi.zero_apply]
        rw [posBirmanSchwingerKernel_apply, potSqrt_unitBallPot x,
          Set.indicator_of_notMem hx_out]; simp)
    rw [h0, smul_eq_mul, mul_eq_zero] at hx
    exact hx.resolve_left (Complex.ofReal_ne_zero.mpr hμ₀_pos.ne')
  have hre_le : (⟪f, unitBallBSOp f⟫_ℂ).re ≤ (⟪absLpL2 f, unitBallBSOp (absLpL2 f)⟫_ℂ).re := by
    rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f (unitBallBSOp f)),
      ← Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (absLpL2 f) (unitBallBSOp (absLpL2 f)))]
    refine integral_mono_ae
      (Complex.reCLM.integrable_comp (L2.integrable_inner f (unitBallBSOp f)))
      (Complex.reCLM.integrable_comp
        (L2.integrable_inner (absLpL2 f) (unitBallBSOp (absLpL2 f)))) ?_
    filter_upwards [(Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm).coeFn_toLp,
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) f,
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) (absLpL2 f)]
      with x habx hKfx hKax
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    change (⟪(f : R3 → ℂ) x, (unitBallBSOp f : R3 → ℂ) x⟫_ℂ).re ≤
      (⟪(absLpL2 f : R3 → ℂ) x, (unitBallBSOp (absLpL2 f) : R3 → ℂ) x⟫_ℂ).re
    rw [RCLike.inner_apply, RCLike.inner_apply, absLpL2, habx]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    rw [Complex.conj_ofReal]
    have h1 : ((unitBallBSOp f : R3 → ℂ) x * conj ((f : R3 → ℂ) x)).re ≤
        ‖(f : R3 → ℂ) x‖ * ‖(unitBallBSOp f : R3 → ℂ) x‖ := by
      calc ((unitBallBSOp f : R3 → ℂ) x * conj ((f : R3 → ℂ) x)).re
          ≤ ‖(unitBallBSOp f : R3 → ℂ) x * conj ((f : R3 → ℂ) x)‖ := Complex.re_le_norm _
        _ = ‖(f : R3 → ℂ) x‖ * ‖(unitBallBSOp f : R3 → ℂ) x‖ := by
            rw [norm_mul, RCLike.norm_conj, mul_comm]
    have h2 : ‖(unitBallBSOp f : R3 → ℂ) x‖ ≤
        ((unitBallBSOp (absLpL2 f) : R3 → ℂ) x).re := by
      rw [unitBallBSOp, posBirmanSchwingerOp_def, hKfx, hKax]
      have h_ae_eq :
          (fun y : R3 ↦ posBirmanSchwingerKernel unitBallPot 0 x y * (absLpL2 f : R3 → ℂ) y)
            =ᵐ[MeasureTheory.volume]
          fun y : R3 ↦
            ((‖posBirmanSchwingerKernel unitBallPot 0 x y * (f : R3 → ℂ) y‖ : ℝ) : ℂ) := by
        filter_upwards [(Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm).coeFn_toLp]
          with y haby
        rw [absLpL2, haby]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
        have hnn_k : 0 ≤ (posBirmanSchwingerKernel unitBallPot 0 x y).re ∧
            posBirmanSchwingerKernel unitBallPot 0 x y =
              ((posBirmanSchwingerKernel unitBallPot 0 x y).re : ℂ) := by
          rw [posBirmanSchwingerKernel_apply]
          exact ⟨by simp only [Complex.ofReal_re]
                    exact mul_nonneg (mul_nonneg (potSqrt_nonneg _ _)
                      (div_nonneg (Real.exp_pos _).le (by positivity))) (potSqrt_nonneg _ _),
            by simp⟩
        rw [norm_mul, hnn_k.2, Complex.norm_real, Real.norm_of_nonneg hnn_k.1,
          Complex.ofReal_mul]
      rw [integral_congr_ae h_ae_eq, integral_complex_ofReal, Complex.ofReal_re]
      exact norm_integral_le_integral_norm _
    have h3 : (((unitBallBSOp (absLpL2 f) : R3 → ℂ) x) * (‖(f : R3 → ℂ) x‖ : ℂ)).re =
        ‖(f : R3 → ℂ) x‖ * ((unitBallBSOp (absLpL2 f) : R3 → ℂ) x).re := by
      rw [mul_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← absLpL2, h3]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hKf_re : (⟪f, unitBallBSOp f⟫_ℂ).re = μ₀ * ‖f‖ ^ 2 := by
    rw [hf_eig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← RCLike.re_to_complex (x := ⟪f, f⟫_ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hK_abs_eig : unitBallBSOp (absLpL2 f) = (μ₀ : ℂ) • absLpL2 f :=
    hK_eq_eig (absLpL2 f) (by rw [norm_absLpL2]; linarith)
  refine ⟨hK_abs_eig, hf_out, ?_⟩
  have hint_f_l1 : Integrable (fun y : R3 ↦ unitBallSet.indicator (fun z ↦ ‖(f : R3 → ℂ) z‖) y)
      MeasureTheory.volume := by
    have hcs := L2.integrable_inner (𝕜 := ℂ) unitBallL2 (absLpL2 f)
    refine (Complex.reCLM.integrable_comp hcs).congr ?_
    filter_upwards [coeFn_unitBallL2,
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm).coeFn_toLp] with y hey hay
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    change (⟪(unitBallL2 : R3 → ℂ) y, (absLpL2 f : R3 → ℂ) y⟫_ℂ).re = _
    rw [hey, absLpL2, hay]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    by_cases hy : y ∈ unitBallSet <;> simp [hy]
  have hint_pos : 0 < ∫ y : R3, unitBallSet.indicator (fun z ↦ ‖(f : R3 → ℂ) z‖) y := by
    by_contra hnp; push Not at hnp
    have h0_int : (∫ y : R3, unitBallSet.indicator (fun z ↦ ‖(f : R3 → ℂ) z‖) y) = 0 :=
      le_antisymm hnp (integral_nonneg fun y ↦
        Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) y)
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) y) hint_f_l1).mp h0_int
    have hf_zero : f = 0 := by
      apply Lp.ext
      filter_upwards [hae0, hf_out, Lp.coeFn_zero ℂ 2 MeasureTheory.volume] with y hy0 hy_out hz
      rw [hz, Pi.zero_apply]
      by_cases hy : y ∈ unitBallSet
      · rw [Set.indicator_of_mem hy] at hy0; exact norm_eq_zero.mp hy0
      · exact hy_out hy
    exact hf_ne hf_zero
  have heq_abs :
      ((μ₀ : ℂ) • absLpL2 f : L2R3) =ᶠ[ae MeasureTheory.volume] (unitBallBSOp (absLpL2 f) : L2R3) :=
    hK_abs_eig.symm ▸ Filter.EventuallyEq.rfl
  filter_upwards [heq_abs, Lp.coeFn_smul (μ₀ : ℂ) (absLpL2 f),
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm).coeFn_toLp,
    MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
      (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) (absLpL2 f)]
    with x hx_eq hsm habx hKax hx_in
  have habx' : (absLpL2 f : R3 → ℂ) x = ((‖(f : R3 → ℂ) x‖ : ℝ) : ℂ) := by
    rw [absLpL2, habx]; rfl
  rw [hsm, Pi.smul_apply, habx', unitBallBSOp, posBirmanSchwingerOp_def, hKax] at hx_eq
  have hx_re := congrArg Complex.re hx_eq
  rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_unitBallKernel_mul (absLpL2 f) x)] at hx_re
  have hlow : ∀ᵐ y : R3 ∂MeasureTheory.volume,
      (8 * Real.pi)⁻¹ * unitBallSet.indicator (fun z ↦ ‖(f : R3 → ℂ) z‖) y ≤
        Complex.reCLM (posBirmanSchwingerKernel unitBallPot 0 x y *
          (absLpL2 f : R3 → ℂ) y) := by
    have hne_x : ∀ᵐ y : R3 ∂MeasureTheory.volume, y ≠ x := by
      change ({x} : Set R3)ᶜ ∈ ae MeasureTheory.volume
      rw [MeasureTheory.mem_ae_iff, compl_compl]; exact measure_singleton x
    filter_upwards [(Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm).coeFn_toLp, hne_x]
      with y haby hyx
    dsimp only [Complex.reCLM_apply]
    rw [absLpL2, haby]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    by_cases hy : y ∈ unitBallSet
    · rw [Set.indicator_of_mem hy, posBirmanSchwingerKernel_apply, potSqrt_unitBallPot x,
        potSqrt_unitBallPot y, Set.indicator_of_mem hx_in, Set.indicator_of_mem hy, Real.sqrt_zero,
        neg_zero, zero_mul, Real.exp_zero, one_mul, mul_one, ← Complex.ofReal_mul,
        Complex.ofReal_re, one_div]
      have hd_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hyx)
      have hd_lt : ‖x - y‖ < 2 := by
        rw [mem_ball_zero_iff] at hx_in hy
        exact (norm_sub_le x y).trans_lt (by linarith)
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, hd_lt])) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy, mul_zero, posBirmanSchwingerKernel_apply,
        potSqrt_unitBallPot y, Set.indicator_of_notMem hy]; simp
  have hle_i := integral_mono_ae (hint_f_l1.const_mul _)
    (Complex.reCLM.integrable_comp (integrable_unitBallKernel_mul (absLpL2 f) x)) hlow
  rw [integral_const_mul] at hle_i
  have hprod_pos : 0 < μ₀ * ‖(f : R3 → ℂ) x‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) hint_pos) (hle_i.trans_eq hx_re.symm)
  exact pos_of_mul_pos_right hprod_pos hμ₀_pos.le

private theorem unitBallBSOp_reLpL2 (f : L2R3) :
    unitBallBSOp (reLpL2 f) = reLpL2 (unitBallBSOp f) := by
  apply Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
      (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) (reLpL2 f),
    (Complex.ofRealCLM.comp_memLp'
      (Complex.reCLM.comp_memLp' (Lp.memLp (unitBallBSOp f)))).coeFn_toLp,
    MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
      (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) f]
    with x hKrx hrx hKfx
  have hrx' : (reLpL2 (unitBallBSOp f) : R3 → ℂ) x = (((unitBallBSOp f : R3 → ℂ) x).re : ℂ) := by
    rw [reLpL2, hrx]; rfl
  rw [hrx', unitBallBSOp, posBirmanSchwingerOp_def, hKrx, hKfx, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_unitBallKernel_mul f x),
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(Complex.ofRealCLM.comp_memLp'
    (Complex.reCLM.comp_memLp' (Lp.memLp f))).coeFn_toLp] with y hry
  change posBirmanSchwingerKernel unitBallPot 0 x y * (reLpL2 f : R3 → ℂ) y = _
  rw [reLpL2, hry]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
  rw [posBirmanSchwingerKernel_apply, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem unitBallBSOp_real_eig_zero {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀)
    (hK_eq_eig : ∀ w : L2R3, μ₀ * ‖w‖ ^ 2 ≤ (⟪w, unitBallBSOp w⟫_ℂ).re →
      unitBallBSOp w = (μ₀ : ℂ) • w)
    {g : L2R3} (hg_eig : unitBallBSOp g = (μ₀ : ℂ) • g)
    (hg_im : ∀ᵐ x : R3 ∂MeasureTheory.volume, ((g : R3 → ℂ) x).im = 0)
    (heg0 : (⟪unitBallL2, g⟫_ℂ).re = 0) : g = 0 := by
  have hvol_pos := volume_real_unitBallSet_pos
  by_contra hg_ne
  obtain ⟨hK_ag, _, hag_pos⟩ := unitBallBSOp_jentzsch hμ₀_pos hK_eq_eig hg_ne hg_eig
  set gp : L2R3 := absLpL2 g + g
  set gm : L2R3 := absLpL2 g - g
  have hK_gp : unitBallBSOp gp = (μ₀ : ℂ) • gp := by
    dsimp only [gp]; rw [map_add, hK_ag, hg_eig, smul_add (μ₀ : ℂ)]
  have hK_gm : unitBallBSOp gm = (μ₀ : ℂ) • gm := by
    dsimp only [gm]; rw [map_sub, hK_ag, hg_eig, smul_sub (μ₀ : ℂ)]
  have hprod0 : ∀ᵐ x : R3 ∂MeasureTheory.volume,
      (gp : R3 → ℂ) x = 0 ∨ (gm : R3 → ℂ) x = 0 := by
    filter_upwards [Lp.coeFn_add (absLpL2 g) g, Lp.coeFn_sub (absLpL2 g) g,
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp g).norm).coeFn_toLp, hg_im]
      with x hadd hsub habx him
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply]
    change ((absLpL2 g : R3 → ℂ) x + (g : R3 → ℂ) x = 0) ∨
      ((absLpL2 g : R3 → ℂ) x - (g : R3 → ℂ) x = 0)
    rw [absLpL2, habx]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    have hgx : (g : R3 → ℂ) x = (((g : R3 → ℂ) x).re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    rw [hgx, Complex.norm_real, Real.norm_eq_abs]
    rcases le_total 0 ((g : R3 → ℂ) x).re with hnn | hnp
    · exact Or.inr (by rw [abs_of_nonneg hnn, sub_self])
    · exact Or.inl (by rw [abs_of_nonpos hnp, ← Complex.ofReal_add, neg_add_cancel,
        Complex.ofReal_zero])
  have hgp_or_gm : gp = 0 ∨ gm = 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨_, _, hgp_pos⟩ := unitBallBSOp_jentzsch hμ₀_pos hK_eq_eig hboth.1 hK_gp
    obtain ⟨_, _, hgm_pos⟩ := unitBallBSOp_jentzsch hμ₀_pos hK_eq_eig hboth.2 hK_gm
    have hvol0 : MeasureTheory.volume unitBallSet = 0 := by
      refine measure_mono_null (s := unitBallSet)
        (t := {x : R3 | ¬ ((x ∈ unitBallSet → 0 < ‖(gp : R3 → ℂ) x‖) ∧
          (x ∈ unitBallSet → 0 < ‖(gm : R3 → ℂ) x‖) ∧
          ((gp : R3 → ℂ) x = 0 ∨ (gm : R3 → ℂ) x = 0))})
        (fun x hx hbad ↦ ?_) ?_
      · obtain ⟨h1, h2, h3⟩ := hbad
        rcases h3 with hz | hz
        · have hp := h1 hx; rw [hz, norm_zero] at hp; linarith
        · have hp := h2 hx; rw [hz, norm_zero] at hp; linarith
      · rw [← ae_iff]
        filter_upwards [hgp_pos, hgm_pos, hprod0] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
    rw [Measure.real_def, hvol0, ENNReal.toReal_zero] at hvol_pos
    linarith
  have hnn_eag : 0 ≤ (⟪unitBallL2, absLpL2 g⟫_ℂ).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner unitBallL2 (absLpL2 g))]
    refine integral_nonneg_of_ae ?_
    filter_upwards [coeFn_unitBallL2,
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp g).norm).coeFn_toLp] with x hex habx
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    change 0 ≤ (⟪(unitBallL2 : R3 → ℂ) x, (absLpL2 g : R3 → ℂ) x⟫_ℂ).re
    rw [hex, absLpL2, habx]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    by_cases hx : x ∈ unitBallSet <;> simp [hx]
  have hint_eg : (⟪unitBallL2, absLpL2 g⟫_ℂ).re = |(⟪unitBallL2, g⟫_ℂ).re| := by
    rcases hgp_or_gm with hgp0 | hgm0
    · nth_rw 2 [eq_neg_of_add_eq_zero_right hgp0]
      rw [inner_neg_right, Complex.neg_re, abs_neg, abs_of_nonneg hnn_eag]
    · nth_rw 2 [(sub_eq_zero.mp hgm0).symm]
      rw [abs_of_nonneg hnn_eag]
  rw [heg0, abs_zero] at hint_eg
  have hcs := L2.integrable_inner (𝕜 := ℂ) unitBallL2 (absLpL2 g)
  rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hcs] at hint_eg
  have hnn_ae : ∀ᵐ x : R3 ∂MeasureTheory.volume,
      0 ≤ Complex.reCLM (⟪(unitBallL2 : R3 → ℂ) x, (absLpL2 g : R3 → ℂ) x⟫_ℂ) := by
    filter_upwards [coeFn_unitBallL2,
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp g).norm).coeFn_toLp] with x hex habx
    dsimp only [Complex.reCLM_apply]
    rw [hex, absLpL2, habx]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    by_cases hx : x ∈ unitBallSet <;> simp [hx]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_ae
    (Complex.reCLM.integrable_comp hcs)).mp hint_eg
  have hvol0 : MeasureTheory.volume unitBallSet = 0 := by
    refine measure_mono_null (s := unitBallSet)
      (t := {x : R3 | ¬ ((x ∈ unitBallSet → 0 < ‖(g : R3 → ℂ) x‖) ∧
        (unitBallL2 : R3 → ℂ) x = unitBallSet.indicator (fun _ ↦ (1 : ℂ)) x ∧
        (absLpL2 g : R3 → ℂ) x = ((‖(g : R3 → ℂ) x‖ : ℝ) : ℂ) ∧
        Complex.reCLM (⟪(unitBallL2 : R3 → ℂ) x, (absLpL2 g : R3 → ℂ) x⟫_ℂ) = 0)})
      (fun x hx hbad ↦ ?_) ?_
    · obtain ⟨hp, hex, habx, hz⟩ := hbad
      have hpx := hp hx
      dsimp only [Complex.reCLM_apply] at hz
      rw [hex, Set.indicator_of_mem hx, habx, RCLike.inner_apply, map_one, mul_one,
        Complex.ofReal_re] at hz
      linarith
    · rw [← ae_iff]
      filter_upwards [hag_pos, coeFn_unitBallL2,
        (Complex.ofRealCLM.comp_memLp' (Lp.memLp g).norm).coeFn_toLp, hae0]
        with x hp hex habx hz
      exact ⟨hp, hex, habx, hz⟩
  rw [Measure.real_def, hvol0, ENNReal.toReal_zero] at hvol_pos
  linarith

private theorem unitBallBSOp_simple {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀)
    (hK_eq_eig : ∀ w : L2R3, μ₀ * ‖w‖ ^ 2 ≤ (⟪w, unitBallBSOp w⟫_ℂ).re →
      unitBallBSOp w = (μ₀ : ℂ) • w)
    {φ₀ : L2R3} (hφ₀_eig : unitBallBSOp φ₀ = (μ₀ : ℂ) • φ₀)
    (heφ₀_ne : ⟪unitBallL2, φ₀⟫_ℂ ≠ 0)
    (f : L2R3) (hf : unitBallBSOp f = (μ₀ : ℂ) • f) : ∃ c : ℂ, f = c • φ₀ := by
  set c : ℂ := ⟪unitBallL2, f⟫_ℂ / ⟪unitBallL2, φ₀⟫_ℂ
  set d : L2R3 := f - c • φ₀
  have hK_d : unitBallBSOp d = (μ₀ : ℂ) • d := by
    dsimp only [d]; rw [map_sub, map_smul, hf, hφ₀_eig, smul_sub, smul_comm]
  have hed0 : ⟪unitBallL2, d⟫_ℂ = 0 := by
    dsimp only [d, c]; rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ heφ₀_ne, sub_self]
  let d_re : L2R3 := reLpL2 d
  let d_im : L2R3 := reLpL2 ((-Complex.I) • d)
  have hd_decomp : d = d_re + Complex.I • d_im := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add d_re (Complex.I • d_im), Lp.coeFn_smul Complex.I d_im,
      (Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (Lp.memLp d))).coeFn_toLp,
      (Complex.ofRealCLM.comp_memLp'
        (Complex.reCLM.comp_memLp' (Lp.memLp ((-Complex.I) • d)))).coeFn_toLp,
      Lp.coeFn_smul (-Complex.I) d] with x hadd hsm hr1 hr2 hnsm
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply]
    change (d : R3 → ℂ) x = (d_re : R3 → ℂ) x + Complex.I • (d_im : R3 → ℂ) x
    dsimp only [d_re, d_im]; rw [reLpL2, hr1, reLpL2, hr2]
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    rw [hnsm, Pi.smul_apply]
    apply Complex.ext <;> simp
  have hK_dre : unitBallBSOp d_re = (μ₀ : ℂ) • d_re := by
    dsimp only [d_re]; rw [unitBallBSOp_reLpL2, hK_d]
    apply Lp.ext
    filter_upwards [(Complex.ofRealCLM.comp_memLp'
        (Complex.reCLM.comp_memLp' (Lp.memLp ((μ₀ : ℂ) • d)))).coeFn_toLp,
      Lp.coeFn_smul (μ₀ : ℂ) (reLpL2 d),
      (Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (Lp.memLp d))).coeFn_toLp,
      Lp.coeFn_smul (μ₀ : ℂ) d] with x h1 h2 h3 h4
    rw [reLpL2, h1, h2, Pi.smul_apply, reLpL2, h3]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    rw [h4, Pi.smul_apply]; simp [Complex.mul_re]
  have hK_dim : unitBallBSOp d_im = (μ₀ : ℂ) • d_im := by
    dsimp only [d_im]; rw [unitBallBSOp_reLpL2, map_smul, hK_d, smul_comm (-Complex.I) (μ₀ : ℂ)]
    apply Lp.ext
    filter_upwards [(Complex.ofRealCLM.comp_memLp'
        (Complex.reCLM.comp_memLp' (Lp.memLp ((μ₀ : ℂ) • ((-Complex.I) • d))))).coeFn_toLp,
      Lp.coeFn_smul (μ₀ : ℂ) (reLpL2 ((-Complex.I) • d)),
      (Complex.ofRealCLM.comp_memLp'
        (Complex.reCLM.comp_memLp' (Lp.memLp ((-Complex.I) • d)))).coeFn_toLp,
      Lp.coeFn_smul (μ₀ : ℂ) ((-Complex.I) • d)] with x h1 h2 h3 h4
    rw [reLpL2, h1, h2, Pi.smul_apply, reLpL2, h3]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    rw [h4, Pi.smul_apply]; simp [Complex.mul_re]
  have hed_re : (⟪unitBallL2, d_re⟫_ℂ).re = 0 := by
    have h1 : (⟪unitBallL2, d_re⟫_ℂ).re = (⟪unitBallL2, d⟫_ℂ).re := by
      rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner unitBallL2 d_re),
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner unitBallL2 d)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unitBallL2, (Complex.ofRealCLM.comp_memLp'
        (Complex.reCLM.comp_memLp' (Lp.memLp d))).coeFn_toLp] with x hex hrx
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      change (⟪(unitBallL2 : R3 → ℂ) x, (d_re : R3 → ℂ) x⟫_ℂ).re = _
      dsimp only [d_re]; rw [hex, reLpL2, hrx]
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
      by_cases hx : x ∈ unitBallSet <;> simp [hx]
    rw [h1, hed0, Complex.zero_re]
  have hed_im : (⟪unitBallL2, d_im⟫_ℂ).re = 0 := by
    have h1 : (⟪unitBallL2, d_im⟫_ℂ).re = (⟪unitBallL2, (-Complex.I) • d⟫_ℂ).re := by
      rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner unitBallL2 d_im),
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner unitBallL2 ((-Complex.I) • d))]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unitBallL2, (Complex.ofRealCLM.comp_memLp'
        (Complex.reCLM.comp_memLp' (Lp.memLp ((-Complex.I) • d)))).coeFn_toLp] with x hex hrx
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      change (⟪(unitBallL2 : R3 → ℂ) x, (d_im : R3 → ℂ) x⟫_ℂ).re = _
      dsimp only [d_im]; rw [hex, reLpL2, hrx]
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
      by_cases hx : x ∈ unitBallSet <;> simp [hx]
    rw [h1, inner_smul_right, hed0, mul_zero, Complex.zero_re]
  have hdre0 : d_re = 0 := unitBallBSOp_real_eig_zero hμ₀_pos hK_eq_eig hK_dre
    (by filter_upwards [(Complex.ofRealCLM.comp_memLp'
          (Complex.reCLM.comp_memLp' (Lp.memLp d))).coeFn_toLp] with x hx
        dsimp only [d_re]; rw [reLpL2, hx]; simp) hed_re
  have hdim0 : d_im = 0 := unitBallBSOp_real_eig_zero hμ₀_pos hK_eq_eig hK_dim
    (by filter_upwards [(Complex.ofRealCLM.comp_memLp'
          (Complex.reCLM.comp_memLp' (Lp.memLp ((-Complex.I) • d)))).coeFn_toLp] with x hx
        dsimp only [d_im]; rw [reLpL2, hx]; simp) hed_im
  refine ⟨c, sub_eq_zero.mp ?_⟩
  change d = 0; rw [hd_decomp, hdre0, hdim0, smul_zero, add_zero]

/-- **Elementary Jentzsch–Perron–Frobenius Witness for `HasSimpleZeroEnergyResonance`**: there
exists an explicit negative step-well potential `V = -c 1_{B(0, 1)} ∈ ℛ` with `(1 + ‖·‖) V ∈ L¹`
and a unit vector `φ ∈ L²(ℝ³)` satisfying `HasSimpleZeroEnergyResonance V hV φ` and the
normalization `⟪φ, sign(V) φ⟫ = -1` (`\label{eq:ZERcondphi}`–`\label{eq:phinormalisation}`). -/
theorem exists_zeroEnergyResonance_potential :
    ∃ (V : R3 → ℝ) (hV : MemRealRollnik V) (φ : L2R3),
      Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume ∧
      HasSimpleZeroEnergyResonance V hV φ ∧
      ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1 := by
  have hvol_pos := volume_real_unitBallSet_pos
  have hK_sa : IsSelfAdjoint unitBallBSOp :=
    isSelfAdjoint_posBirmanSchwingerOp memRealRollnik_unitBallPot le_rfl
  have hK_comp : IsCompactOperator unitBallBSOp :=
    MeasureTheory.Lp.isCompactOperator_hilbertSchmidtIntegralOfKernel _
  obtain ⟨μ₀, hμ₀_pos, _, hK_eq_eig, ψ₀, hψ₀_ne, hψ₀_eig⟩ :=
    compact_selfAdjoint_top_eigenvalue unitBallBSOp hK_sa hK_comp re_inner_unitBallBSOp_pos
  have hψ₀_norm : 0 < ‖ψ₀‖ := norm_pos_iff.mpr hψ₀_ne
  let φ₀ : L2R3 := ((‖ψ₀‖⁻¹ : ℝ) : ℂ) • absLpL2 ψ₀
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    dsimp only [φ₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hψ₀_norm.le),
      norm_absLpL2, inv_mul_cancel₀ hψ₀_norm.ne']
  have hφ₀_ne : φ₀ ≠ 0 := norm_ne_zero_iff.mp (hφ₀_norm ▸ one_ne_zero)
  obtain ⟨hK_abs_ψ₀, _, _⟩ := unitBallBSOp_jentzsch hμ₀_pos hK_eq_eig hψ₀_ne hψ₀_eig
  have hφ₀_eig : unitBallBSOp φ₀ = (μ₀ : ℂ) • φ₀ := by
    dsimp only [φ₀]; rw [map_smul, hK_abs_ψ₀, smul_comm]
  obtain ⟨_, hφ₀_out, hφ₀_pos⟩ := unitBallBSOp_jentzsch hμ₀_pos hK_eq_eig hφ₀_ne hφ₀_eig
  have hφ₀_real_nn : ∀ᵐ x : R3 ∂MeasureTheory.volume,
      (φ₀ : R3 → ℂ) x = ((‖(φ₀ : R3 → ℂ) x‖ : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_smul ((‖ψ₀‖⁻¹ : ℝ) : ℂ) (absLpL2 ψ₀),
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp ψ₀).norm).coeFn_toLp] with x hsm habx
    dsimp only [φ₀]
    rw [hsm, Pi.smul_apply, absLpL2, habx]; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hψ₀_norm.le) (norm_nonneg _))]
  have heφ₀_re_pos : 0 < (⟪unitBallL2, φ₀⟫_ℂ).re := by
    have hcs := L2.integrable_inner (𝕜 := ℂ) unitBallL2 φ₀
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hcs]
    by_contra hnp; push Not at hnp
    have hnn_ae : ∀ᵐ x : R3 ∂MeasureTheory.volume,
        0 ≤ Complex.reCLM (⟪(unitBallL2 : R3 → ℂ) x, (φ₀ : R3 → ℂ) x⟫_ℂ) := by
      filter_upwards [coeFn_unitBallL2, hφ₀_real_nn] with x hex hrx
      dsimp only [Complex.reCLM_apply]; rw [hex, hrx]
      by_cases hx : x ∈ unitBallSet <;> simp [hx]
    have h0_int : (∫ x : R3, Complex.reCLM (⟪(unitBallL2 : R3 → ℂ) x, (φ₀ : R3 → ℂ) x⟫_ℂ)) = 0 :=
      le_antisymm hnp (integral_nonneg_of_ae hnn_ae)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_ae
      (Complex.reCLM.integrable_comp hcs)).mp h0_int
    have hvol0 : MeasureTheory.volume unitBallSet = 0 := by
      refine measure_mono_null (s := unitBallSet)
        (t := {x : R3 | ¬ (x ∈ unitBallSet → 0 < ‖(φ₀ : R3 → ℂ) x‖ ∧
          (unitBallL2 : R3 → ℂ) x = unitBallSet.indicator (fun _ ↦ (1 : ℂ)) x ∧
          (φ₀ : R3 → ℂ) x = ((‖(φ₀ : R3 → ℂ) x‖ : ℝ) : ℂ) ∧
          Complex.reCLM (⟪(unitBallL2 : R3 → ℂ) x, (φ₀ : R3 → ℂ) x⟫_ℂ) = 0)})
        (fun x hx hbad ↦ ?_) ?_
      · obtain ⟨hp, hex, hrx, hz⟩ := hbad hx
        dsimp only [Complex.reCLM_apply] at hz
        rw [hex, Set.indicator_of_mem hx, hrx, RCLike.inner_apply, map_one, mul_one,
          Complex.ofReal_re] at hz
        linarith
      · rw [← ae_iff]
        filter_upwards [hφ₀_pos, coeFn_unitBallL2, hφ₀_real_nn, hae0] with x hp hex hrx hz hx
        exact ⟨hp hx, hex, hrx, hz⟩
    rw [Measure.real_def, hvol0, ENNReal.toReal_zero] at hvol_pos
    linarith
  have heφ₀_ne : ⟪unitBallL2, φ₀⟫_ℂ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at heφ₀_re_pos; linarith
  let V (x : R3) : ℝ := -μ₀⁻¹ * unitBallPot x
  have hV_lp : MemLp V (ENNReal.ofReal (3 / 2)) MeasureTheory.volume :=
    memLp_three_halves_unitBallPot.const_mul (-μ₀⁻¹)
  have hV : MemRealRollnik V := memRealRollnik_of_memLp_three_halves hV_lp
  have hV_int : Integrable V MeasureTheory.volume := integrable_unitBallPot.const_mul (-μ₀⁻¹)
  have hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume := by
    refine (integrable_unitBallPot.const_mul (2 * μ₀⁻¹)).mono'
      (((continuous_const.add continuous_norm).aestronglyMeasurable).mul
        hV_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    dsimp only [V, unitBallPot]
    by_cases hx : x ∈ unitBallSet
    · rw [Set.indicator_of_mem hx, mul_one, mul_neg, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hμ₀_pos.le))]
      have hnx : ‖x‖ < 1 := by rwa [mem_ball_zero_iff] at hx
      nlinarith [inv_nonneg.mpr hμ₀_pos.le]
    · simp [Set.indicator_of_notMem hx]
  have hB_eq : birmanSchwingerOp V hV 0 le_rfl = -(((μ₀⁻¹ : ℝ) : ℂ) • unitBallBSOp) := by
    ext f : 1
    rw [neg_apply, _root_.smul_apply]
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_birmanSchwingerKernel hV le_rfl) f,
      Lp.coeFn_neg (((μ₀⁻¹ : ℝ) : ℂ) • unitBallBSOp f),
      Lp.coeFn_smul ((μ₀⁻¹ : ℝ) : ℂ) (unitBallBSOp f),
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_posBirmanSchwingerKernel memRealRollnik_unitBallPot le_rfl) f]
      with x hBx hnx hsx hKx
    rw [birmanSchwingerOp_def, hBx, hnx, Pi.neg_apply, hsx, Pi.smul_apply,
      unitBallBSOp, posBirmanSchwingerOp_def, hKx, smul_eq_mul, ← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [birmanSchwingerKernel_apply, posBirmanSchwingerKernel_apply, ← mul_assoc]
    congr 1
    have hk_pt : potSignedSqrt V x *
        (Real.exp (-Real.sqrt 0 * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) * potSqrt V y =
        -μ₀⁻¹ * (potSqrt unitBallPot x *
          (Real.exp (-Real.sqrt 0 * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
          potSqrt unitBallPot y) := by
      dsimp only [V]
      by_cases hxy : x ∈ unitBallSet ∧ y ∈ unitBallSet
      · have hVx : -μ₀⁻¹ * unitBallPot x = -μ₀⁻¹ := by
          simp [unitBallPot, Set.indicator_of_mem hxy.1]
        have hVy : -μ₀⁻¹ * unitBallPot y = -μ₀⁻¹ := by
          simp [unitBallPot, Set.indicator_of_mem hxy.2]
        have hneg_inv : -μ₀⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hμ₀_pos)
        rw [potSignedSqrt_apply, potSign_apply, potSqrt_apply, potSqrt_apply, hVx, hVy,
          potSqrt_unitBallPot x, potSqrt_unitBallPot y, Set.indicator_of_mem hxy.1,
          Set.indicator_of_mem hxy.2]
        simp only [not_lt_of_gt hneg_inv, hneg_inv, ↓reduceIte, abs_neg,
          abs_of_pos (inv_pos.mpr hμ₀_pos)]
        have hsq : Real.sqrt μ₀⁻¹ * Real.sqrt μ₀⁻¹ = μ₀⁻¹ :=
          Real.mul_self_sqrt (inv_nonneg.mpr hμ₀_pos.le)
        linear_combination -(Real.exp (-Real.sqrt 0 * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) * hsq
      · by_cases hx : x ∈ unitBallSet
        · have hy : y ∉ unitBallSet := fun hy ↦ hxy ⟨hx, hy⟩
          have hVy : -μ₀⁻¹ * unitBallPot y = 0 := by simp [unitBallPot, Set.indicator_of_notMem hy]
          rw [potSqrt_apply, hVy, potSqrt_unitBallPot y, Set.indicator_of_notMem hy]; simp
        · have hVx : -μ₀⁻¹ * unitBallPot x = 0 := by simp [unitBallPot, Set.indicator_of_notMem hx]
          rw [potSignedSqrt_apply, potSqrt_apply, hVx, potSqrt_unitBallPot x,
            Set.indicator_of_notMem hx]; simp
    rw [hk_pt]; push_cast; ring
  have hB_eig_iff (f : L2R3) :
      birmanSchwingerOp V hV 0 le_rfl f = -f ↔ unitBallBSOp f = (μ₀ : ℂ) • f := by
    rw [hB_eq, neg_apply, _root_.smul_apply, neg_inj]
    constructor
    · intro h
      have h1 := congrArg ((μ₀ : ℂ) • ·) h
      rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hμ₀_pos.ne', Complex.ofReal_one,
        one_smul] at h1
    · intro h
      rw [h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ₀_pos.ne', Complex.ofReal_one,
        one_smul]
  have hvφ₀_ne : (∫ x : R3, (potSqrt V x : ℂ) * (φ₀ : R3 → ℂ) x) ≠ 0 := by
    have heq_int : (∫ x : R3, (potSqrt V x : ℂ) * (φ₀ : R3 → ℂ) x) =
        ((Real.sqrt μ₀⁻¹ : ℝ) : ℂ) * ⟪unitBallL2, φ₀⟫_ℂ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unitBallL2] with x hex
      rw [hex]
      by_cases hx : x ∈ unitBallSet
      · have hVx : V x = -μ₀⁻¹ := by dsimp [V, unitBallPot]; simp [Set.indicator_of_mem hx]
        rw [Set.indicator_of_mem hx, RCLike.inner_apply, map_one, mul_one, potSqrt_apply, hVx,
          abs_neg, abs_of_pos (inv_pos.mpr hμ₀_pos)]
      · have hVx : V x = 0 := by dsimp [V, unitBallPot]; simp [Set.indicator_of_notMem hx]
        rw [Set.indicator_of_notMem hx, RCLike.inner_apply, map_zero, mul_zero, mul_zero,
          potSqrt_apply, hVx, abs_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    rw [heq_int]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (inv_pos.mpr hμ₀_pos)).ne') heφ₀_ne
  have hres : HasSimpleZeroEnergyResonance V hV φ₀ :=
    ⟨hφ₀_ne, (hB_eig_iff φ₀).mpr hφ₀_eig,
      fun g hg ↦ unitBallBSOp_simple hμ₀_pos hK_eq_eig hφ₀_eig heφ₀_ne g ((hB_eig_iff g).mp hg),
      (not_memLp_resonancePsi_iff_integral_ne_zero hV_w φ₀).mpr hvφ₀_ne⟩
  have hnorm_φ₀ : ⟪φ₀, potSignCLM V hV.aestronglyMeasurable φ₀⟫_ℂ = -1 := by
    have hsign_eq : potSignCLM V hV.aestronglyMeasurable φ₀ = -φ₀ := by
      apply Lp.ext
      filter_upwards [coeFn_potSignCLM V hV.aestronglyMeasurable φ₀,
        Lp.coeFn_neg φ₀, hφ₀_out] with x hsx hnx hx_out
      rw [hsx, hnx, Pi.neg_apply]
      by_cases hx : x ∈ unitBallSet
      · have hVx : V x < 0 := by
          dsimp [V, unitBallPot]; rw [Set.indicator_of_mem hx, mul_one]
          exact neg_lt_zero.mpr (inv_pos.mpr hμ₀_pos)
        rw [potSign_apply]
        simp [not_lt_of_gt hVx, hVx]
      · simp [hx_out hx]
    rw [hsign_eq, inner_neg_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hφ₀_norm]
    norm_num
  exact ⟨V, hV, φ₀, hV_w, hres, hnorm_φ₀⟩

/-- **Complete Joint Non-Vacuity Witness for Theorem 2.3(ii)**: simultaneous inhabitation of
`T > 0`, non-zero `w` satisfying `IsAdmissibleHartreePotential w`, `V ∈ ℛ` with
`(1 + ‖·‖) V ∈ L¹(ℝ³)`, `IsScalingDistortion η` with `distortionSlope0 η = 1`, `φ ∈ L²(ℝ³)`
satisfying `HasSimpleZeroEnergyResonance V hV φ` and `⟪φ, sign(V) φ⟫ = -1`, non-zero initial datum
`a ∈ L²(ℝ³)`, and negative scattering parameter `α = resonanceScatteringParam η V φ < 0`. -/
theorem exists_thm_main1_part_ii_witness :
    ∃ (T : ℝ) (w V : R3 → ℝ) (hV : MemRealRollnik V) (η : ℝ → ℝ) (φ a : L2R3),
      0 < T ∧ IsAdmissibleHartreePotential w ∧ ¬ (w =ᵐ[MeasureTheory.volume] 0) ∧
      Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume ∧
      IsScalingDistortion η ∧ HasSimpleZeroEnergyResonance V hV φ ∧
      ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1 ∧
      a ≠ 0 ∧ resonanceScatteringParam η V φ < 0 := by
  obtain ⟨w, hw, _, hw_ne0⟩ := exists_admissibleHartreePotential_pos
  obtain ⟨η, hη, hη_sl⟩ := exists_isScalingDistortion_slope_pos
  obtain ⟨V, hV, φ, hV_w, hres, hnorm⟩ := exists_zeroEnergyResonance_potential
  have hV_int := integrable_of_integrable_one_add_norm_mul hV_w
  have hint_ne : (∫ x : R3, (V x : ℂ) * resonancePsi V φ x) ≠ 0 := by
    rw [integral_potMul_resonancePsi hV hV_int hres.2.1, neg_ne_zero]
    exact (not_memLp_resonancePsi_iff_integral_ne_zero hV_w φ).mp hres.2.2.2
  have hα_neg : resonanceScatteringParam η V φ < 0 := by
    rw [resonanceScatteringParam_def, hη_sl]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hint_ne))
  exact ⟨1, w, V, hV, η, φ, φ, one_pos, hw, hw_ne0, hV_w, hη, hres, hnorm, hres.1, hα_neg⟩

/-! ### Section 2: Public Witness Theorems for `README.md#formalization-notes` -/

/-- **Erratum 1 Witness (`main.tex`, line 1372, Appendix B)**: for every `\alpha < 0`, the printed
prefactor radicand `-2 * |\alpha|` is strictly negative on `ℝ` (`Real.sqrt (-2 * |\alpha|) = 0`),
whereas `-2 * \alpha = 2 * |\alpha| > 0` yields the unit-norm `L²(ℝ³)` eigenfunction
`pointInteractionBoundState \alpha h\alpha`. -/
theorem errata_appB_boundState_radicand_neg {α : ℝ} (hα : α < 0) :
    -2 * |α| < 0 ∧ Real.sqrt (-2 * |α|) = 0 ∧ -2 * α = 2 * |α| ∧
      ‖pointInteractionBoundState α hα‖ = 1 :=
  ⟨by linarith [abs_pos.mpr hα.ne],
    Real.sqrt_eq_zero_of_nonpos (by linarith [abs_nonneg α]),
    by rw [abs_of_neg hα]; ring,
    norm_pointInteractionBoundState hα⟩

/-- **Erratum 2 Witness (`main.tex`, line 300)**: there exist `V ∈ ℛ`
with `(1 + ‖·‖) V ∈ L¹(ℝ³)` and `φ ∈ L²(ℝ³)` satisfying `HasSimpleZeroEnergyResonance V hV φ`
such that `∫ V(x) ψ(x) dx = -∫ v(x) φ(x) dx` and `∫ V(x) ψ(x) dx ≠ ∫ v(x) φ(x) dx`. -/
theorem errata_eq_psiL2locnotL2_sign :
    ∃ (V : R3 → ℝ) (hV : MemRealRollnik V) (φ : L2R3),
      Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume ∧
      HasSimpleZeroEnergyResonance V hV φ ∧
      (∫ x : R3, (V x : ℂ) * resonancePsi V φ x) =
        -(∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x) ∧
      (∫ x : R3, (V x : ℂ) * resonancePsi V φ x) ≠
        ∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x := by
  obtain ⟨V, hV, φ, hV_w, hres, _⟩ := exists_zeroEnergyResonance_potential
  have hV_int := integrable_of_integrable_one_add_norm_mul hV_w
  have heq := integral_potMul_resonancePsi hV hV_int hres.2.1
  have hne0 := (not_memLp_resonancePsi_iff_integral_ne_zero hV_w φ).mp hres.2.2.2
  refine ⟨V, hV, φ, hV_w, hres, heq, fun hsame ↦ hne0 ?_⟩
  have h2 : (2 : ℂ) * ∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x = 0 := by
    linear_combination heq - hsame
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Erratum 3 Witness (`main.tex`, line 603, Proposition 3.5(ii) `\label{eq:convF2}`)**: there
exist `V ∈ ℛ` with `(1 + ‖·‖) V ∈ L¹(ℝ³)` and a complex-phase-rotated resonance eigenfunction
`φ ∈ L²(ℝ³)` satisfying `HasSimpleZeroEnergyResonance V hV φ` and `⟪φ, sign(V) φ⟫_ℂ = -1` for which
`(∫ v(x) φ(x) dx)² ≠ ((‖∫ v(x) φ(x) dx‖ ^ 2 : ℝ) : ℂ)`. -/
theorem errata_prop3_5_ii_complex_phase_sq :
    ∃ (V : R3 → ℝ) (hV : MemRealRollnik V) (φ : L2R3),
      Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume ∧
      HasSimpleZeroEnergyResonance V hV φ ∧
      ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1 ∧
      (∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x) ^ 2 ≠
        ((‖∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨V, hV, φ₀, hV_w, hres₀, hnorm₀⟩ := exists_zeroEnergyResonance_potential
  set I₀ : ℂ := ∫ x : R3, (potSqrt V x : ℂ) * (φ₀ : R3 → ℂ) x
  have hI₀_ne : I₀ ≠ 0 := (not_memLp_resonancePsi_iff_integral_ne_zero hV_w φ₀).mp hres₀.2.2.2
  have hI₀_norm_pos : 0 < ‖I₀‖ := norm_pos_iff.mpr hI₀_ne
  set u_ph : ℂ := Complex.I * (‖I₀‖ : ℂ) / I₀
  have hu_norm : ‖u_ph‖ = 1 := by
    dsimp only [u_ph]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hI₀_norm_pos.le, div_self hI₀_norm_pos.ne']
  have hu_ne : u_ph ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
  let φ : L2R3 := u_ph • φ₀
  have hint_φ : (∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x) = Complex.I * (‖I₀‖ : ℂ) := by
    have heq : (∫ x : R3, (potSqrt V x : ℂ) * (φ : R3 → ℂ) x) = u_ph * I₀ := by
      dsimp only [I₀]; rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul u_ph φ₀] with x hx
      dsimp only [φ] at hx ⊢
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; dsimp only [u_ph]; exact div_mul_cancel₀ _ hI₀_ne
  have hres : HasSimpleZeroEnergyResonance V hV φ := by
    refine ⟨smul_ne_zero hu_ne hres₀.1, ?_, fun g hg ↦ ?_, ?_⟩
    · dsimp only [φ]; rw [map_smul, hres₀.2.1, smul_neg]
    · obtain ⟨c, hc⟩ := hres₀.2.2.1 g hg
      refine ⟨c * u_ph⁻¹, ?_⟩
      dsimp only [φ]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ hu_ne, mul_one, hc]
    · rw [not_memLp_resonancePsi_iff_integral_ne_zero hV_w φ, hint_φ]
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hI₀_norm_pos.ne')
  have hnorm : ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1 := by
    dsimp only [φ]
    rw [map_smul, inner_smul_left, inner_smul_right, hnorm₀, mul_neg_one, mul_neg,
      Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
  refine ⟨V, hV, φ, hV_w, hres, hnorm, ?_⟩
  rw [hint_φ, mul_pow, Complex.I_sq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hI₀_norm_pos.le]
  intro hbad
  have hre := congrArg Complex.re hbad
  simp only [neg_one_mul, ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hre
  have hpos : 0 < ‖I₀‖ ^ 2 := sq_pos_of_pos hI₀_norm_pos
  linarith

end Papers.arxiv_2209_07207
