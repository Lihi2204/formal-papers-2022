module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07939.MixingCore
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chebyshev Good-Subset Extraction in $\mathbb{R}_{\ge 0}^\infty$

This module provides the shared $\mathbb{R}_{\ge 0}^\infty$-valued Chebyshev extraction machinery
used in Proposition 2.6 and Corollary 2.7 of M. R. Azimi and Z. Naghdi,
*Subspace-hypercyclic conditional type operators on $L^p$-spaces* (`arXiv:2211.07939`,
`main.tex:626-757`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section ChebyshevExtract

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Private Chebyshev Measure Estimates -/

private lemma measure_lt_of_norm_lt_ce {μ : @Measure X m₀} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {g : Lp ℝ p μ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hg : ‖g‖ < r) {S : Set X}
    (hS : ∀ᵐ x ∂(μ.restrict S), a ≤ |g x|) :
    μ S < ENNReal.ofReal ((r / a) ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have heLp_lt : eLpNorm (g : X → ℝ) p μ < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), ← Lp.norm_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hg
  have hlint_lt : ∫⁻ x, ‖(g : X → ℝ) x‖ₑ ^ p.toReal ∂μ < ENNReal.ofReal (r ^ p.toReal) := by
    have hpow := ENNReal.rpow_lt_rpow heLp_lt hpr_pos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable g),
      ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos hr] at hpow
    exact hpow
  have hmul_lt : μ S * ENNReal.ofReal (a ^ p.toReal) < ENNReal.ofReal (r ^ p.toReal) := by
    calc μ S * ENNReal.ofReal (a ^ p.toReal)
        = ∫⁻ _ in S, ENNReal.ofReal (a ^ p.toReal) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, ‖(g : X → ℝ) x‖ₑ ^ p.toReal ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hS] with x hx
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hx hpr_pos.le)
      _ ≤ ∫⁻ x, ‖(g : X → ℝ) x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
      _ < ENNReal.ofReal (r ^ p.toReal) := hlint_lt
  have hdiv : ENNReal.ofReal (r ^ p.toReal) =
      ENNReal.ofReal ((r / a) ^ p.toReal) * ENNReal.ofReal (a ^ p.toReal) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le ha.le) _),
      ← Real.mul_rpow (div_nonneg hr.le ha.le) ha.le, div_mul_cancel₀ _ ha.ne']
  rw [hdiv] at hmul_lt
  exact (ENNReal.mul_lt_mul_iff_left
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne' ENNReal.ofReal_ne_top).mp hmul_lt

private lemma measure_bad_pullback_lt_ce (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (n : ℕ) [SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n))]
    [SigmaFinite ((Measure.map (φ^[n]) μ).trim hm)]
    (hW_loc : IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_fin : μ F < ⊤)
    (hdisj : μ (F ∩ (φ^[n]) ⁻¹' F) = 0)
    {f : Lp ℝ p μ} (hf_mem : f ∈ lpMeas ℝ ℝ m p μ) {f' : X → ℝ}
    (hf'_meas : StronglyMeasurable[m] f') (hf_eq : (f : X → ℝ) =ᵐ[μ] f')
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    (hTn_dist : ‖((condWeightedCompCLM hm μ p φ u hu) ^ n) f -
      indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)‖ < ε₁ ^ 2) :
    μ {x ∈ F | ε₁ ≤ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
      |condExpPullback hm μ φ hφ_meas n (iterCondWeight hm μ φ u n) x * f' x|} <
      ENNReal.ofReal (ε₁ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let m_n := m.comap (φ^[n])
  have hm_n : m_n ≤ m₀ := comap_iterate_le hm hφ_meas n
  let W := iterCondWeight hm μ φ u n
  let h := rnDerivIterSub hm μ φ n
  let Q := condExpPullback hm μ φ hφ_meas n W
  let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)
  let g : Lp ℝ p μ := ((condWeightedCompCLM hm μ p φ u hu) ^ n) f - χF
  let B : Set X := {x ∈ F | ε₁ ≤ (h x) ^ (1 / p.toReal) * |Q x * f' x|}
  have hB_meas : MeasurableSet[m] B := hF_meas.inter
    ((((stronglyMeasurable_rnDerivIterSub hm μ φ n).measurable.pow_const _).mul
      ((stronglyMeasurable_condExpPullback hm μ φ hφ_meas n W).mul hf'_meas).norm.measurable)
      measurableSet_Ici)
  have hg_lint : ∫⁻ x, ‖sigmaCondExp hm_n μ (g : X → ℝ) x‖ₑ ^ p.toReal ∂μ <
      ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) := by
    have heLp : eLpNorm (sigmaCondExp hm_n μ (g : X → ℝ)) p μ < ENNReal.ofReal (ε₁ ^ 2) := by
      refine (eLpNorm_sigmaCondExp_le_eLpNorm (hm := hm_n) Fact.out).trans_lt ?_
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), ← Lp.norm_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε₁_pos)).mpr hTn_dist
    have hpow := ENNReal.rpow_lt_rpow heLp hpr_pos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        ((stronglyMeasurable_sigmaCondExp hm_n μ (g : X → ℝ)).mono hm_n).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hε₁_pos)] at hpow
    exact hpow
  let g₁ : X → ℝ := fun x ↦ W x * f' ((φ^[n]) x)
  let g₂ : X → ℝ := F.indicator (fun _ ↦ (1 : ℝ))
  have hg₁_ae : (((condWeightedCompCLM hm μ p φ u hu) ^ n) f : X → ℝ) =ᵐ[μ] g₁ := by
    filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc hf_mem n,
      (hφ_qmp.iterate n).ae_eq_comp hf_eq] with x h1 h2
    dsimp only [Function.comp_apply] at h2; rw [h1, h2]
  have hg₂_ae : (χF : X → ℝ) =ᵐ[μ] g₂ :=
    indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (1 : ℝ))
  have hg_ae : (g : X → ℝ) =ᵐ[μ] g₁ - g₂ := by
    filter_upwards [Lp.coeFn_sub (((condWeightedCompCLM hm μ p φ u hu) ^ n) f) χF,
      hg₁_ae, hg₂_ae] with x h1 h2 h3
    change (g : Lp ℝ p μ) x = g₁ x - g₂ x; rw [h1, Pi.sub_apply, h2, h3]
  have hg₁_loc : IsLocallyIntegrableOnSubalgebra hm_n μ g₁ :=
    .of_memLp Fact.out ((Lp.memLp (((condWeightedCompCLM hm μ p φ u hu) ^ n) f)).ae_eq hg₁_ae)
  have hg₂_loc : IsLocallyIntegrableOnSubalgebra hm_n μ g₂ :=
    .of_memLp Fact.out ((Lp.memLp χF).ae_eq hg₂_ae)
  have hcond_g₁ : sigmaCondExp hm_n μ g₁ =ᵐ[μ] fun x ↦ Q ((φ^[n]) x) * f' ((φ^[n]) x) := by
    refine (sigmaCondExp_mul_of_aestronglyMeasurable_right
      (hf'_meas.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
      hW_loc hg₁_loc).trans ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Q, W, Function.comp_apply]
      rw [condExpPullback_apply_iterate hm μ φ hφ_meas n (iterCondWeight hm μ φ u n) x]
  have hcond_g₂_zero : ∀ᵐ x ∂(μ.restrict ((φ^[n]) ⁻¹' F)), sigmaCondExp hm_n μ g₂ x = 0 := by
    have hpre_meas : MeasurableSet[m_n] ((φ^[n]) ⁻¹' F) := ⟨F, hF_meas, rfl⟩
    have hind_zero : ((φ^[n]) ⁻¹' F).indicator g₂ =ᵐ[μ] (0 : X → ℝ) := by
      have hnot : ∀ᵐ x ∂μ, x ∉ ((φ^[n]) ⁻¹' F) ∩ F := by
        rw [ae_iff, Set.inter_comm]; simpa only [not_not, Set.ofPred_mem_eq] using hdisj
      filter_upwards [hnot] with x hx
      by_cases hx1 : x ∈ (φ^[n]) ⁻¹' F
      · simp [g₂, Set.indicator_of_mem hx1, Set.indicator_of_notMem (fun hF ↦ hx ⟨hx1, hF⟩)]
      · simp [Set.indicator_of_notMem hx1]
    have h0 : sigmaCondExp hm_n μ (0 : X → ℝ) =ᵐ[μ] (0 : X → ℝ) := by
      simpa using sigmaCondExp_smul (hm := hm_n) (μ := μ) (0 : ℝ) (0 : X → ℝ)
    filter_upwards [ae_restrict_of_ae (((sigmaCondExp_indicator hpre_meas hg₂_loc).symm.trans
      (sigmaCondExp_congr_ae (hm := hm_n) hind_zero)).trans h0),
      ae_restrict_mem (hm_n _ hpre_meas)] with x hx hxmem
    simpa [Set.indicator_of_mem hxmem] using hx
  have hcond_B : ∀ᵐ x ∂(μ.restrict ((φ^[n]) ⁻¹' B)),
      sigmaCondExp hm_n μ (g : X → ℝ) x = Q ((φ^[n]) x) * f' ((φ^[n]) x) := by
    filter_upwards [ae_restrict_of_ae ((sigmaCondExp_congr_ae (hm := hm_n) hg_ae).trans
        (sigmaCondExp_sub hg₁_loc hg₂_loc)),
      ae_restrict_of_ae hcond_g₁,
      ae_restrict_of_ae_restrict_of_subset (Set.preimage_mono (fun _ hx ↦ hx.1)) hcond_g₂_zero]
      with x h1 h2 h3
    simp [h1, h2, h3]
  have hlint_eq : ∫⁻ x in (φ^[n]) ⁻¹' B, ‖Q ((φ^[n]) x) * f' ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ =
      ∫⁻ x in B, ‖Q x * f' x‖ₑ ^ p.toReal * ENNReal.ofReal (h x) ∂μ :=
    setLIntegral_comp_iterate_eq_ofReal_rnDerivIterSub hm hφ_qmp n
      (((stronglyMeasurable_condExpPullback hm μ φ hφ_meas n W).mul hf'_meas).eNorm.pow_const _)
      hB_meas
  have hB_strict : μ B * ENNReal.ofReal (ε₁ ^ p.toReal) < ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) := by
    calc μ B * ENNReal.ofReal (ε₁ ^ p.toReal)
        = ∫⁻ _ in B, ENNReal.ofReal (ε₁ ^ p.toReal) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in B, ‖Q x * f' x‖ₑ ^ p.toReal * ENNReal.ofReal (h x) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (hm B hB_meas)] with x hxB
          have hh_nn : 0 ≤ h x := rnDerivIterSub_nonneg hm μ φ n x
          have hpow_eq : ((h x) ^ (1 / p.toReal) * |Q x * f' x|) ^ p.toReal =
              |Q x * f' x| ^ p.toReal * h x := by
            rw [Real.mul_rpow (Real.rpow_nonneg hh_nn _) (abs_nonneg _),
              ← Real.rpow_mul hh_nn, one_div_mul_cancel hpr_pos.ne', Real.rpow_one, mul_comm]
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), ← hpow_eq]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε₁_pos.le hxB.2 hpr_pos.le)
      _ = ∫⁻ x in (φ^[n]) ⁻¹' B, ‖Q ((φ^[n]) x) * f' ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ := hlint_eq.symm
      _ = ∫⁻ x in (φ^[n]) ⁻¹' B, ‖sigmaCondExp hm_n μ (g : X → ℝ) x‖ₑ ^ p.toReal ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hcond_B] with x hx; rw [hx]
      _ ≤ ∫⁻ x, ‖sigmaCondExp hm_n μ (g : X → ℝ) x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
      _ < ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) := hg_lint
  have hmul : ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) =
      ENNReal.ofReal (ε₁ ^ p.toReal) * ENNReal.ofReal (ε₁ ^ p.toReal) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε₁_pos.le _),
      ← Real.mul_rpow hε₁_pos.le hε₁_pos.le, sq]
  rw [hmul] at hB_strict
  exact (ENNReal.mul_lt_mul_iff_left
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε₁_pos _)).ne' ENNReal.ofReal_ne_top).mp
    hB_strict

/-! ## Public Extraction Theorems -/

/-- The indicator function $\mathbf{1}_F$ of an $\mathcal{A}$-measurable set of finite measure
belongs to $L^p(\mathcal{A})$. -/
theorem indicatorConstLp_mem_lpMeas_ce (hm : m ≤ m₀) {μ : @Measure X m₀} {p : ℝ≥0∞}
    {F : Set X} (hF : MeasurableSet[m] F) (hFfin : μ F < ⊤) (c : ℝ) :
    indicatorConstLp p (hm F hF) hFfin.ne c ∈ lpMeas ℝ ℝ m p μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact (stronglyMeasurable_const.indicator hF).aestronglyMeasurable.congr
    (indicatorConstLp_coeFn (p := p) (hs := hm F hF) (hμs := hFfin.ne) (c := c)).symm

/-- Chooses Chebyshev threshold parameters $(\varepsilon_1, \delta_4, \eta, N_0, N_1)$ for a
finitely non-mixing transformation and target tolerance $\varepsilon > 0$. -/
theorem exists_chebyshev_params (hm : m ≤ m₀) {μ : @Measure X m₀} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {φ : X → X} (hφ_fnm : IsFinitelyNonMixing μ φ)
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_pos : 0 < μ F) (hF_fin : μ F < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ε₁ : ℝ) (δ₄ η : ℝ≥0∞) (N₀ N₁ : ℕ),
      0 < ε₁ ∧ ε₁ < 1 ∧ ε₁ / (1 - ε₁) ≤ ε ∧
      δ₄ + δ₄ + δ₄ + δ₄ ≤ min (μ F) (ENNReal.ofReal ε) ∧
      ENNReal.ofReal (ε₁ ^ p.toReal) ≤ min δ₄ η ∧
      (∀ n > N₀, ∀ R : Set X, MeasurableSet[m₀] R → μ R < η → μ (F ∩ (φ^[n]) ⁻¹' R) < δ₄) ∧
      (∀ n > N₁, μ (F ∩ (φ^[n]) ⁻¹' F) = 0) := by
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  let δ : ℝ≥0∞ := min (μ F) (ENNReal.ofReal ε)
  have hδ : 0 < δ := lt_min hF_pos (ENNReal.ofReal_pos.mpr hε)
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_ne_top : δ' ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
  let δ₄ : ℝ≥0∞ := δ' / 4
  have hδ₄_pos : 0 < δ₄ := ENNReal.div_pos (lt_min hδ zero_lt_one).ne' (by norm_num)
  have hδ₄_sum : δ₄ + δ₄ + δ₄ + δ₄ ≤ δ := by
    have h4 : (4 : ℝ≥0∞) * δ₄ = δ' := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    calc δ₄ + δ₄ + δ₄ + δ₄ = (4 : ℝ≥0∞) * δ₄ := by ring
      _ = δ' := h4
      _ ≤ δ := min_le_left δ 1
  obtain ⟨η, N₀, hη_pos, hη⟩ := hφ_fnm.exists_preimage_measure_lt (hm F hF_meas) hF_fin hδ₄_pos
  obtain ⟨N₁, hN₁⟩ := (isFinitelyNonMixing_iff.mp hφ_fnm) F (hm F hF_meas) hF_fin
  have hmin_ne_top : min δ₄ η ≠ ⊤ :=
    ((min_le_left δ₄ η).trans_lt (ENNReal.div_lt_top hδ'_ne_top (by norm_num))).ne
  let γ : ℝ := (min δ₄ η).toReal
  have hγ_pos : 0 < γ := ENNReal.toReal_pos (lt_min hδ₄_pos hη_pos).ne' hmin_ne_top
  let ε₁ : ℝ := min (ε / (1 + ε)) (min (1 / 2) (γ ^ (1 / p.toReal)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (div_pos hε (by linarith)) (lt_min (by norm_num) (Real.rpow_pos_of_pos hγ_pos _))
  have hε₁_lt : ε₁ < 1 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hε₁_ratio : ε₁ / (1 - ε₁) ≤ ε := by
    have h1 : ε₁ ≤ ε / (1 + ε) := min_le_left _ _
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)] at h1
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ε₁)]; linarith
  have hε₁_pow : ENNReal.ofReal (ε₁ ^ p.toReal) ≤ min δ₄ η := by
    have hle : ε₁ ≤ γ ^ (1 / p.toReal) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : ε₁ ^ p.toReal ≤ γ :=
      (Real.rpow_le_rpow hε₁_pos.le hle hpr_pos.le).trans_eq
        (by rw [← Real.rpow_mul hγ_pos.le, one_div_mul_cancel hpr_pos.ne', Real.rpow_one])
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_toReal hmin_ne_top)
  exact ⟨ε₁, δ₄, η, N₀, N₁, hε₁_pos, hε₁_lt, hε₁_ratio, hδ₄_sum, hε₁_pow, hη,
    fun n hn ↦ (hN₁ n hn).1⟩

/-- **Chebyshev Good-Subset Extraction**: extracts an $\mathcal{A}$-measurable subset
$V \subseteq F$ with small complement measure and $\mathbb{R}_{\ge 0}^\infty$ restricted
$L^\infty$ bounds $\le \varepsilon$ from a vector $f \in L^p(\mathcal{A})$ whose iterate
$T_u^n f$ and $f$ itself both lie within $\varepsilon_1^2$ of $\mathbf{1}_F$. -/
theorem exists_good_subset_of_near_indicator (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (n : ℕ) (hW_loc : IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_fin : μ F < ⊤)
    (hdisj : μ (F ∩ (φ^[n]) ⁻¹' F) = 0)
    {ε ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₁_ratio : ε₁ / (1 - ε₁) ≤ ε)
    {δ δ₄ η : ℝ≥0∞} (hδ₄_sum : δ₄ + δ₄ + δ₄ + δ₄ ≤ δ)
    (hε₁_pow : ENNReal.ofReal (ε₁ ^ p.toReal) ≤ min δ₄ η)
    (hη : ∀ R : Set X, MeasurableSet[m₀] R → μ R < η → μ (F ∩ (φ^[n]) ⁻¹' R) < δ₄)
    {f : Lp ℝ p μ} (hf_mem : f ∈ lpMeas ℝ ℝ m p μ)
    (hf_dist : ‖f - indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)‖ < ε₁ ^ 2)
    (hTn_dist : ‖((condWeightedCompCLM hm μ p φ u hu) ^ n) f -
      indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)‖ < ε₁ ^ 2) :
    ∃ V : Set X, MeasurableSet[m] V ∧ V ⊆ F ∧ μ (F \ V) < δ ∧
      essSupInvRestrict μ V (iterCondWeight hm μ φ u n) ≤ ENNReal.ofReal ε ∧
      essSupRestrict μ V (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)) ≤ ENNReal.ofReal ε := by
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isNormalTransformation_iff.mp hφ).1
  let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)
  have hf_aem : AEStronglyMeasurable[m] (f : X → ℝ) μ :=
    (mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)).mp hf_mem
  let f' : X → ℝ := hf_aem.mk (f : X → ℝ)
  have hf'_meas : StronglyMeasurable[m] f' := hf_aem.stronglyMeasurable_mk
  have hf_eq : (f : X → ℝ) =ᵐ[μ] f' := hf_aem.ae_eq_mk
  have hφn_meas : Measurable[m, m] (φ^[n]) := hφ_meas.iterate n
  let W := iterCondWeight hm μ φ u n
  let h := rnDerivIterSub hm μ φ n
  let Q := condExpPullback hm μ φ hφ_meas n W
  let P : Set X := {x ∈ F | ε₁ ≤ |f' x - 1|}
  let R : Set X := {x ∈ Fᶜ | ε₁ ≤ |f' x|}
  let S : Set X := {x ∈ F | ε₁ ≤ |W x * f' ((φ^[n]) x) - 1|}
  let B : Set X := {x ∈ F | ε₁ ≤ (h x) ^ (1 / p.toReal) * |Q x * f' x|}
  have hP_meas : MeasurableSet[m] P :=
    hF_meas.inter ((hf'_meas.sub stronglyMeasurable_const).norm.measurable measurableSet_Ici)
  have hR_meas : MeasurableSet[m] R :=
    hF_meas.compl.inter (hf'_meas.norm.measurable measurableSet_Ici)
  have hS_meas : MeasurableSet[m] S := hF_meas.inter
    ((((stronglyMeasurable_iterCondWeight hm μ hφ_meas u n).mul
      (hf'_meas.comp_measurable hφn_meas)).sub stronglyMeasurable_const).norm.measurable
      measurableSet_Ici)
  have hB_meas : MeasurableSet[m] B := hF_meas.inter
    ((((stronglyMeasurable_rnDerivIterSub hm μ φ n).measurable.pow_const _).mul
      ((stronglyMeasurable_condExpPullback hm μ φ hφ_meas n W).mul hf'_meas).norm.measurable)
      measurableSet_Ici)
  have hf_sub_ae : (f - χF : Lp ℝ p μ) =ᵐ[μ] fun x ↦ f' x - F.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_sub f χF, hf_eq,
      indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (1 : ℝ))]
      with x h1 h2 h3
    change (f - χF : Lp ℝ p μ) x = f' x - F.indicator (fun _ ↦ (1 : ℝ)) x
    rw [h1, Pi.sub_apply, h2, h3]
  have hP_lt : μ P < δ₄ := by
    have hlt := measure_lt_of_norm_lt_ce hp_top (sq_pos_of_pos hε₁_pos) hε₁_pos hf_dist (S := P)
      (by filter_upwards [ae_restrict_of_ae hf_sub_ae, ae_restrict_mem (hm P hP_meas)] with x hx hxP
          rw [hx, Set.indicator_of_mem hxP.1]; exact hxP.2)
    rw [sq, mul_div_cancel_right₀ ε₁ hε₁_pos.ne'] at hlt
    exact hlt.trans_le (hε₁_pow.trans (min_le_left _ _))
  have hR_pre_lt : μ (F ∩ (φ^[n]) ⁻¹' R) < δ₄ := by
    have hlt := measure_lt_of_norm_lt_ce hp_top (sq_pos_of_pos hε₁_pos) hε₁_pos hf_dist (S := R)
      (by filter_upwards [ae_restrict_of_ae hf_sub_ae, ae_restrict_mem (hm R hR_meas)] with x hx hxR
          rw [hx, Set.indicator_of_notMem hxR.1, sub_zero]; exact hxR.2)
    rw [sq, mul_div_cancel_right₀ ε₁ hε₁_pos.ne'] at hlt
    exact hη R (hm R hR_meas) (hlt.trans_le (hε₁_pow.trans (min_le_right _ _)))
  have hS_lt : μ S < δ₄ := by
    have hTn_sub_ae : (((condWeightedCompCLM hm μ p φ u hu) ^ n) f - χF : Lp ℝ p μ) =ᵐ[μ]
        fun x ↦ W x * f' ((φ^[n]) x) - F.indicator (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [Lp.coeFn_sub (((condWeightedCompCLM hm μ p φ u hu) ^ n) f) χF,
        coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc hf_mem n,
        (hφ_qmp.iterate n).ae_eq_comp hf_eq,
        indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (1 : ℝ))]
        with x h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h3
      change (((condWeightedCompCLM hm μ p φ u hu) ^ n) f - χF : Lp ℝ p μ) x =
        W x * f' ((φ^[n]) x) - F.indicator (fun _ ↦ 1) x
      rw [h1, Pi.sub_apply, h2, h3, h4]
    have hlt := measure_lt_of_norm_lt_ce hp_top (sq_pos_of_pos hε₁_pos) hε₁_pos hTn_dist (S := S)
      (by filter_upwards [ae_restrict_of_ae hTn_sub_ae,
        ae_restrict_mem (hm S hS_meas)] with x hx hxS
          rw [hx, Set.indicator_of_mem hxS.1]; exact hxS.2)
    rw [sq, mul_div_cancel_right₀ ε₁ hε₁_pos.ne'] at hlt
    exact hlt.trans_le (hε₁_pow.trans (min_le_left _ _))
  have hB_lt : μ B < δ₄ := by
    have : SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n)) :=
      hsub.sigmaFinite_trim_comap_iterate hm hφ_qmp hφ_meas n
    have : SigmaFinite ((Measure.map (φ^[n]) μ).trim hm) :=
      sigmaFinite_trim_map_iterate_of_comap hm hφ_meas n this
    exact (measure_bad_pullback_lt_ce hm μ p hp_top hφ_qmp hφ_meas hu hu_loc n hW_loc
      hF_meas hF_fin hdisj hf_mem hf'_meas hf_eq hε₁_pos hTn_dist).trans_le
      (hε₁_pow.trans (min_le_left _ _))
  let V : Set X := F \ (P ∪ (φ^[n]) ⁻¹' R ∪ S ∪ B)
  have hV_meas : MeasurableSet[m] V :=
    hF_meas.diff (((hP_meas.union (hφn_meas hR_meas)).union hS_meas).union hB_meas)
  have hFV_lt : μ (F \ V) < δ := by
    have hcov : F \ V ⊆ (P ∪ (F ∩ (φ^[n]) ⁻¹' R)) ∪ (S ∪ B) := by
      intro x ⟨hxF, hxV⟩
      have hxbad : x ∈ P ∪ (φ^[n]) ⁻¹' R ∪ S ∪ B := by by_contra hnb; exact hxV ⟨hxF, hnb⟩
      rcases hxbad with ((hxP | hxR) | hxS) | hxB
      · exact Or.inl (Or.inl hxP)
      · exact Or.inl (Or.inr ⟨hxF, hxR⟩)
      · exact Or.inr (Or.inl hxS)
      · exact Or.inr (Or.inr hxB)
    calc μ (F \ V) ≤ μ ((P ∪ (F ∩ (φ^[n]) ⁻¹' R)) ∪ (S ∪ B)) := measure_mono hcov
      _ ≤ (μ P + μ (F ∩ (φ^[n]) ⁻¹' R)) + (μ S + μ B) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ < (δ₄ + δ₄) + (δ₄ + δ₄) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hP_lt hR_pre_lt) (ENNReal.add_lt_add hS_lt hB_lt)
      _ ≤ δ := by rw [← add_assoc]; exact hδ₄_sum
  have hess_inv : essSupInvRestrict μ V W ≤ ENNReal.ofReal ε := by
    rw [essSupInvRestrict_le_iff]
    have hnotF : ∀ᵐ x ∂μ, x ∉ F ∩ (φ^[n]) ⁻¹' F := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hdisj
    filter_upwards [ae_restrict_mem (hm V hV_meas), ae_restrict_of_ae hnotF] with x hxV hxnotF
    have hfφ_lt : |f' ((φ^[n]) x)| < ε₁ := by
      by_contra hge
      exact hxV.2 (Or.inl (Or.inl (Or.inr ⟨fun hmem ↦ hxnotF ⟨hxV.1, hmem⟩, not_lt.mp hge⟩)))
    have hWf_lt : |W x * f' ((φ^[n]) x) - 1| < ε₁ := by
      by_contra hge; exact hxV.2 (Or.inl (Or.inr ⟨hxV.1, not_lt.mp hge⟩))
    have hWf_gt : 1 - ε₁ < |W x| * |f' ((φ^[n]) x)| := by
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (W x * f' ((φ^[n]) x))
      rw [abs_sub_comm, abs_one, abs_mul] at htri; linarith
    have hW_pos : 0 < |W x| := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (abs_nonneg _), zero_mul] at hWf_gt; linarith
    have hinv_le : |W x|⁻¹ ≤ ε := by
      have h1 : 1 - ε₁ < |W x| * ε₁ := hWf_gt.trans (mul_lt_mul_of_pos_left hfφ_lt hW_pos)
      have h2 : |W x|⁻¹ ≤ ε₁ / (1 - ε₁) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hW_pos (by linarith : (0 : ℝ) < 1 - ε₁)]; linarith
      exact h2.trans hε₁_ratio
    rw [← ENNReal.ofReal_inv_of_pos hW_pos]
    exact ENNReal.ofReal_le_ofReal hinv_le
  have hess_pull : essSupRestrict μ V (fun x ↦ (h x) ^ (1 / p.toReal) *
      W ((normalInverse μ φ)^[n] x)) ≤ ENNReal.ofReal ε := by
    have hW_loc_m : IsLocallyIntegrableOnSubalgebra hm μ W :=
      isLocallyIntegrableOnSubalgebra_of_comap_iterate hm hφ_qmp hφ_meas hsub n hW_loc
    have hQ_ae : Q =ᵐ[μ] fun x ↦ W ((normalInverse μ φ)^[n] x) :=
      condExpPullback_ae_eq_comp_normalInverse_iterate hm hφ hφ_meas hsub n
        (stronglyMeasurable_iterCondWeight hm μ hφ_meas u n) hW_loc_m
    rw [essSupRestrict_le_iff]
    filter_upwards [ae_restrict_mem (hm V hV_meas), ae_restrict_of_ae hQ_ae] with x hxV hxQ
    rw [← hxQ]
    have hf_close : |f' x - 1| < ε₁ := by
      by_contra hge; exact hxV.2 (Or.inl (Or.inl (Or.inl ⟨hxV.1, not_lt.mp hge⟩)))
    have hf_gt : 1 - ε₁ < |f' x| := by
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (f' x)
      rw [abs_sub_comm, abs_one] at htri; linarith
    have hB_lt_x : (h x) ^ (1 / p.toReal) * |Q x * f' x| < ε₁ := by
      by_contra hge; exact hxV.2 (Or.inr ⟨hxV.1, not_lt.mp hge⟩)
    have hhr_nn : 0 ≤ (h x) ^ (1 / p.toReal) :=
      Real.rpow_nonneg (rnDerivIterSub_nonneg hm μ φ n x) _
    have hprod_le : |(h x) ^ (1 / p.toReal) * Q x| * (1 - ε₁) ≤ ε₁ := by
      rw [abs_mul, abs_of_nonneg hhr_nn]
      calc (h x) ^ (1 / p.toReal) * |Q x| * (1 - ε₁)
          ≤ (h x) ^ (1 / p.toReal) * |Q x| * |f' x| :=
            mul_le_mul_of_nonneg_left hf_gt.le (mul_nonneg hhr_nn (abs_nonneg _))
        _ = (h x) ^ (1 / p.toReal) * |Q x * f' x| := by rw [mul_assoc, abs_mul]
        _ ≤ ε₁ := hB_lt_x.le
    exact ENNReal.ofReal_le_ofReal
      (((le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ε₁)).mpr hprod_le).trans hε₁_ratio)
  exact ⟨V, hV_meas, Set.sdiff_subset, hFV_lt, hess_inv, hess_pull⟩

private lemma isSubspaceHypercyclicVector_pow_ce {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E} {x : E}
    (hx : IsSubspaceHypercyclicVector T M x) (k : ℕ) :
    IsSubspaceHypercyclicVector T M ((T ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ']; exact ih.apply

/-- $\mathbb{R}_{\ge 0}^\infty$-valued necessary condition for subspace-hypercyclicity of $T_u$
with a normal finitely non-mixing transformation, with pullback conditional expectation rewritten
via `normalInverse`. -/
theorem exists_good_seq_of_isSubspaceHypercyclic (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hφ_fnm : IsFinitelyNonMixing μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    (hhyp : IsSubspaceHypercyclic (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_pos : 0 < μ F) (hF_fin : μ F < ⊤) :
    ∃ (V : ℕ → Set X) (n : ℕ → ℕ),
      (∀ k, MeasurableSet[m] (V k) ∧ V k ⊆ F) ∧
      Tendsto (fun k ↦ μ (F \ V k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)))
        atTop (nhds 0) ∧
      Tendsto (fun k ↦ essSupRestrict μ (V k) (fun x ↦
        (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)))
        atTop (nhds 0) := by
  classical
  let T := condWeightedCompCLM hm μ p φ u hu
  have hsub : IsSubalgebraAeSurjective m μ φ :=
    isSubalgebraAeSurjective_of_denseRange hm μ p hp_top hφ_meas hu hu_loc
      (hhyp.denseRange_on_subspace (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu))
  obtain ⟨f₀, _, hf₀_hyp⟩ :=
    hhyp.exists_mem_subspace_hypercyclic (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu)
  let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)
  have hχF_mem : χF ∈ lpMeas ℝ ℝ m p μ := indicatorConstLp_mem_lpMeas_ce hm hF_meas hF_fin 1
  have hstep : ∀ k : ℕ, ∃ (Vk : Set X) (nk : ℕ),
      MeasurableSet[m] Vk ∧ Vk ⊆ F ∧
      μ (F \ Vk) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      essSupInvRestrict μ Vk (iterCondWeight hm μ φ u nk) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      essSupRestrict μ Vk (fun x ↦ (rnDerivIterSub hm μ φ nk x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u nk ((normalInverse μ φ)^[nk] x)) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨ε₁, δ₄, η, N₀, N₁, hε₁_pos, hε₁_lt, hε₁_ratio, hδ₄_sum, hε₁_pow, hη, hdisj⟩ :=
      exists_chebyshev_params hm hp_top hφ_fnm hF_meas hF_pos hF_fin
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    obtain ⟨z, hdist_f, hz_orb⟩ := Metric.dense_iff.mp (isSubspaceHypercyclicVector_iff.mp
      hf₀_hyp).2.2 ⟨χF, hχF_mem⟩ (ε₁ ^ 2) (sq_pos_of_pos hε₁_pos)
    rcases mem_orbit_iff.mp hz_orb with ⟨m_idx, hm_idx⟩
    let f : Lp ℝ p μ := (z : Lp ℝ p μ)
    have hf_dist : ‖f - χF‖ < ε₁ ^ 2 := by
      have h1 : dist (z : Lp ℝ p μ) χF < ε₁ ^ 2 := hdist_f; rwa [dist_eq_norm] at h1
    have hf_hyp : IsSubspaceHypercyclicVector T (lpMeas ℝ ℝ m p μ) f := by
      have hfk : (T ^ m_idx) f₀ = f := hm_idx
      rw [← hfk]; exact isSubspaceHypercyclicVector_pow_ce hf₀_hyp m_idx
    let N : ℕ := max N₀ N₁ + 1
    obtain ⟨w, hdist_Tn, ⟨j, hj⟩⟩ :=
      Metric.dense_iff.mp (hf_hyp.dense_tail_orbit N) ⟨χF, hχF_mem⟩ (ε₁ ^ 2)
        (sq_pos_of_pos hε₁_pos)
    let nk : ℕ := j + N
    have hTn_dist : ‖(T ^ nk) f - χF‖ < ε₁ ^ 2 := by
      have h1 : dist (w : Lp ℝ p μ) χF < ε₁ ^ 2 := hdist_Tn
      rw [dist_eq_norm] at h1; simpa only [← hj, nk] using h1
    obtain ⟨Vk, hVk_meas, hVk_sub, hFV_lt, hinv, hpull⟩ :=
      exists_good_subset_of_near_indicator hm μ p hp_top hφ hφ_meas hsub hu hu_loc nk (hW_loc nk)
        hF_meas hF_fin (hdisj nk (by omega)) hε₁_pos hε₁_lt hε₁_ratio hδ₄_sum hε₁_pow
        (hη nk (by omega)) z.2 hf_dist hTn_dist
    exact ⟨Vk, nk, hVk_meas, hVk_sub, hFV_lt.trans_le (min_le_right _ _), hinv, hpull⟩
  choose V n hV_meas hV_sub hFV hinv hpull using hstep
  have htend_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨V, n, fun k ↦ ⟨hV_meas k, hV_sub k⟩, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) (fun k ↦ (hFV k).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) hinv
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) hpull

end ChebyshevExtract

end Papers.arxiv_2211_07939
