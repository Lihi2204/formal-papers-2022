module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2203_02460.EulerMoments

/-!
# Counterexample to Literal `\eqref{rglo}` for Non-Negative $\alpha \in (0, 1/2)$

Constructs an explicit `SingleWienerSpace` counterexample showing that the literal statement of
`\eqref{rglo}` (`main.tex:229–231`),
$$\mathbb{E}[|X^n_t - X^n_s|^p] \le C_p |t - s|^{p(\alpha + 1/2)},$$
fails for every $\alpha \in (0, 1/2)$ and $p \ge 2$ when $T = 1$, $X_0 = 0$, $\sigma \equiv 1$,
and $n = 1$ (realized by $X^1_t = t^\alpha W_t$, which satisfies
$\mathbb{E}[|X^1_{1/2 + \delta} - X^1_{1/2}|^2] \ge (1/2)^{2\alpha} \delta \gg \delta^{2\alpha + 1}$
as $\delta \downarrow 0$). See `EulerMoments.lean` for the repaired bound carrying the exact
$\mathbf{1}_{\alpha \ge 0} n^{-p\alpha} |t - s|^{p/2}$ term.

## Main declarations

* `Papers.arxiv_2203_02460.not_eulerVolterra_literal_rglo_at_one`: counterexample at $n = 1$ on
  `SingleWienerSpace` for every $\alpha \in (0, 1/2)$ and $p \ge 2$.
* `Papers.arxiv_2203_02460.not_eulerVolterra_literal_rglo`: uniform-in-$n$ counterexample on
  `SingleWienerSpace` for every $\alpha \in (0, 1/2)$ and $p \ge 2$.
* `Papers.arxiv_2203_02460.not_forall_eulerVolterra_literal_rglo`: refutation of the universal
  literal Eq. (3.4) claim across probability spaces and $\alpha \in (-1/2, 1/2)$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - Section 3 `\eqref{rglo}` (`L229–231`): disproved literally by
    `not_eulerVolterra_literal_rglo` and `not_forall_eulerVolterra_literal_rglo`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

private lemma eLpNorm_const_toReal_le_disproof {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) (q : ℝ≥0∞) :
    (eLpNorm (fun _ : Ω ↦ c) q P).toReal ≤ |c| := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    simp
  · rw [eLpNorm_const c hq0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma exists_two_mul_ge_disproof (p : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ p ≤ ((2 * k : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  have h1 : p ≤ (max m 1 : ℕ) := hm.trans (by exact_mod_cast le_max_left m 1)
  have h2 : ((max m 1 : ℕ) : ℝ) ≤ ((2 * max m 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (max m 1) zero_lt_two
  exact h1.trans h2

private lemma rpow_half_integral_sq_le_integral_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {k : ℕ}
    (hf : MemLp f (2 * k : ℕ) P) {p : ℝ} (hp : 2 ≤ p) (hpk : p ≤ (2 * k : ℕ)) :
    (∫ ω, (f ω) ^ 2 ∂P) ^ (p / 2) ≤ ∫ ω, |f ω| ^ p ∂P := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hp_le_2k : ENNReal.ofReal p ≤ (2 * k : ℕ) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hpk
  have hf_p : MemLp f (ENNReal.ofReal p) P := hf.mono_exponent hp_le_2k
  have hf_2 : MemLp f 2 P := hf.mono_exponent (by
    calc (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := h2_le_p
      _ ≤ (2 * k : ℕ) := hp_le_2k)
  have hnorm_le : eLpNorm f 2 P ≤ eLpNorm f (ENNReal.ofReal p) P :=
    eLpNorm_le_eLpNorm_of_exponent_le h2_le_p
  have hl2 : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm f 2 P ^ (2 : ℝ) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hf_2.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  have hlp : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = eLpNorm f (ENNReal.ofReal p) P ^ p := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hf_p.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp_pos.le, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  have hrpow_le : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) ^ (p / 2) ≤ ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P := by
    rw [hl2, hlp, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
    exact ENNReal.rpow_le_rpow hnorm_le hp_pos.le
  have hl2_eq : (∫ ω, (f ω) ^ 2 ∂P) = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P).toReal := by
    have hcongr : (fun ω ↦ ENNReal.ofReal ((f ω) ^ 2)) = fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rw [← hcongr, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)]
    exact hf_2.aestronglyMeasurable.pow 2
  have hlp_eq : (∫ ω, |f ω| ^ p ∂P) = (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P).toReal := by
    have hcongr : (fun ω ↦ ENNReal.ofReal (|f ω| ^ p)) = fun ω ↦ ‖f ω‖ₑ ^ p := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [← hcongr, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact (hf_p.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable.congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have hlp_ne_top : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P ≠ ⊤ := by
    rw [hlp]
    exact ENNReal.rpow_ne_top_of_nonneg hp_pos.le hf_p.eLpNorm_ne_top
  rw [hl2_eq, hlp_eq, ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono hlp_ne_top hrpow_le

private lemma euler_step1_kernel_ae_eq (t : ℝ≥0) (ht : t ≤ 1) (α : ℝ) (T' : ℝ≥0) :
    Function.uncurry (fun (s : ℝ≥0) (_ : SingleWienerSpace) ↦
        eulerVolterraKernel 1 α (t : ℝ) (s : ℝ) * (1 : ℝ)) =ᵐ[(timeMeasure T').prod
        stdWienerInfinitePi]
      Function.uncurry (fun (s : ℝ≥0) (_ : SingleWienerSpace) ↦
        (t : ℝ) ^ α * if s ≤ t then (1 : ℝ) else 0) := by
  have hioc_null : ((timeMeasure T').prod stdWienerInfinitePi) ((Ioc (0 : ℝ≥0) T')ᶜ ×ˢ Set.univ) =
      0 := by
    have h0 : timeMeasure T' (Ioc (0 : ℝ≥0) T')ᶜ = 0 := by
      rw [TauCeti.Probability.timeMeasure_apply T' measurableSet_Ioc.compl, Set.compl_inter_self,
        Set.image_empty, measure_empty]
    rw [Measure.prod_prod, h0, zero_mul]
  have ht_null : ((timeMeasure T').prod stdWienerInfinitePi) (({t} : Set ℝ≥0) ×ˢ Set.univ) = 0 := by
    have h0 : timeMeasure T' {t} = 0 := by
      rw [TauCeti.Probability.timeMeasure_apply T' (measurableSet_singleton t)]
      refine measure_mono_null (Set.image_subset_iff.mpr fun x hx ↦ ?_) (measure_singleton (t : ℝ))
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at hx
      simp [hx.1]
    rw [Measure.prod_prod, h0, zero_mul]
  have hpair : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(timeMeasure T').prod stdWienerInfinitePi,
      p.1 ∈ Ioc (0 : ℝ≥0) T' ∧ p.1 ≠ t := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hioc_null ht_null)
    by_cases h1 : p.1 ∈ Ioc (0 : ℝ≥0) T'
    · right
      exact ⟨by simpa only [Set.mem_singleton_iff, ne_eq, not_not] using not_and.mp hp h1,
        trivial⟩
    · left
      exact ⟨h1, trivial⟩
  filter_upwards [hpair] with p ⟨_, hp_ne⟩
  dsimp only [Function.uncurry]
  rw [eulerVolterraKernel_def, mul_one]
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · have hltr : (p.1 : ℝ) < (t : ℝ) := hlt
    have hs1 : (p.1 : ℝ) < 1 := hltr.trans_le (by exact_mod_cast ht)
    have hfl : Nat.floor (p.1 : ℝ) = 0 := Nat.floor_eq_zero.mpr hs1
    rw [ite_eq_left hltr, ite_eq_left hlt.le, mul_one, etaGrid_def]
    simp [hfl]
  · have hnlt : ¬ (p.1 : ℝ) < (t : ℝ) := not_lt.mpr hgt.le
    have hnle : ¬ p.1 ≤ t := not_le.mpr hgt
    rw [ite_eq_right hnlt, ite_eq_right hnle, mul_zero]

private lemma singleWiener_det_step_bi (c : ℝ) (t : ℝ≥0) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
      (fun s (_ : SingleWienerSpace) ↦ c * if s ≤ t then (1 : ℝ) else 0) := by
  have hmeas : Measurable (fun s : ℝ≥0 ↦ c * if s ≤ t then (1 : ℝ) else 0) :=
    measurable_const.mul (measurable_const.ite measurableSet_Iic measurable_const)
  have hpred : IsStronglyPredictable singleWienerFiltration
      (fun s (_ : SingleWienerSpace) ↦ c * if s ≤ t then (1 : ℝ) else 0) :=
    (hmeas.comp singleWienerFiltration.measurable_fst_predictable).stronglyMeasurable
  refine brownianIntegrable_of_bound hpred (K := |c|) fun s _ ↦ ?_
  split_ifs <;> simp

private lemma singleWiener_step_diff_bi (α : ℝ) (s t : ℝ≥0) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
      ((fun r (_ : SingleWienerSpace) ↦ (t : ℝ) ^ α * if r ≤ t then (1 : ℝ) else 0) -
       (fun r (_ : SingleWienerSpace) ↦ (s : ℝ) ^ α * if r ≤ s then (1 : ℝ) else 0)) := by
  have hmeas : Measurable (fun r : ℝ≥0 ↦
      (t : ℝ) ^ α * (if r ≤ t then (1 : ℝ) else 0) -
      (s : ℝ) ^ α * (if r ≤ s then (1 : ℝ) else 0)) :=
    (measurable_const.mul (measurable_const.ite measurableSet_Iic measurable_const)).sub
      (measurable_const.mul (measurable_const.ite measurableSet_Iic measurable_const))
  have hpred : IsStronglyPredictable singleWienerFiltration
      ((fun r (_ : SingleWienerSpace) ↦ (t : ℝ) ^ α * if r ≤ t then (1 : ℝ) else 0) -
       (fun r (_ : SingleWienerSpace) ↦ (s : ℝ) ^ α * if r ≤ s then (1 : ℝ) else 0)) :=
    (hmeas.comp singleWienerFiltration.measurable_fst_predictable).stronglyMeasurable
  refine brownianIntegrable_of_bound hpred (K := (t : ℝ) ^ α + (s : ℝ) ^ α) fun r _ ↦ ?_
  dsimp only [Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg t.coe_nonneg _),
      Real.rpow_nonneg t.coe_nonneg]
  · split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg s.coe_nonneg _),
      Real.rpow_nonneg s.coe_nonneg]

private lemma singleWiener_step_sq_lower {α : ℝ} (s t δ : ℝ≥0) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (hst : s ≤ t) (hts_eq : (t : ℝ) - (s : ℝ) = (δ : ℝ)) (hs_eq : (s : ℝ) = 1 / 2)
    (hα_pos : 0 < α)
    {X_ex : ℝ≥0 → SingleWienerSpace → ℝ}
    (hstep_ae : ∀ u : ℝ≥0, u ≤ 1 →
      isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
        (fun r (_ : SingleWienerSpace) ↦ (u : ℝ) ^ α * if r ≤ u then (1 : ℝ) else 0) u
        =ᵐ[stdWienerInfinitePi] X_ex u) :
    (1 / 2 : ℝ) ^ (2 * α) * (δ : ℝ) ≤
      ∫ ω, (X_ex t ω - X_ex s ω) ^ 2 ∂stdWienerInfinitePi := by
  let ℱ := singleWienerFiltration
  let P := stdWienerInfinitePi
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  have hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ gluedWienerProcess r ω) :=
    .of_forall continuous_gluedWienerProcess
  let Ht : ℝ≥0 → SingleWienerSpace → ℝ := fun r _ ↦ (t : ℝ) ^ α * if r ≤ t then 1 else 0
  let Hs : ℝ≥0 → SingleWienerSpace → ℝ := fun r _ ↦ (s : ℝ) ^ α * if r ≤ s then 1 else 0
  have hstop_t : hW.itoIntegral Ht t =ᵐ[P] hW.itoIntegral Ht 1 := by
    have hcut : (fun r ω ↦ if r ≤ t then Ht r ω else 0) = Ht := by
      ext r ω; dsimp only [Ht]; split_ifs <;> ring
    have hind := (hW.itoIntegral_indicator_Iic_indist hc
      (singleWiener_det_step_bi ((t : ℝ) ^ α) t) t).ae_eq_eval 1
    rw [hcut, min_eq_right ht1] at hind
    exact hind.symm
  have hstop_s : hW.itoIntegral Hs s =ᵐ[P] hW.itoIntegral Hs 1 := by
    have hcut : (fun r ω ↦ if r ≤ s then Hs r ω else 0) = Hs := by
      ext r ω; dsimp only [Hs]; split_ifs <;> ring
    have hind := (hW.itoIntegral_indicator_Iic_indist hc
      (singleWiener_det_step_bi ((s : ℝ) ^ α) s) s).ae_eq_eval 1
    rw [hcut, min_eq_right hs1] at hind
    exact hind.symm
  have hsub_ito := (hW.itoIntegral_sub_indist hc (singleWiener_det_step_bi ((t : ℝ) ^ α) t)
    (singleWiener_det_step_bi ((s : ℝ) ^ α) s)).ae_eq_eval 1
  have hdiff_ae : (fun ω ↦ X_ex t ω - X_ex s ω) =ᵐ[P] hW.itoIntegral (Ht - Hs) 1 := by
    filter_upwards [hstep_ae t ht1, hstep_ae s hs1, hstop_t, hstop_s, hsub_ito] with
      ω h1 h2 h3 h4 h5
    rw [← h1, ← h2, h3, h4]
    exact h5.symm
  have hbi_diff := singleWiener_step_diff_bi α s t
  have hsq_eq : ∫ ω, (X_ex t ω - X_ex s ω) ^ 2 ∂P =
      ∫ ω, (hW.itoIntegral (Ht - Hs) 1 ω) ^ 2 ∂P :=
    integral_congr_ae (hdiff_ae.mono fun ω h ↦ by simp [h])
  rw [hsq_eq, hW.integral_sq_itoIntegral hc hbi_diff 1]
  let gr : ℝ → ℝ := fun r ↦
    ((t : ℝ) ^ α * (if r ≤ (t : ℝ) then 1 else 0) -
      (s : ℝ) ^ α * (if r ≤ (s : ℝ) then 1 else 0)) ^ 2
  have hg_meas : Measurable gr := by
    have h1 : Measurable (fun r : ℝ ↦ (t : ℝ) ^ α * if r ≤ (t : ℝ) then 1 else 0) :=
      measurable_const.mul (measurable_const.ite measurableSet_Iic measurable_const)
    have h2 : Measurable (fun r : ℝ ↦ (s : ℝ) ^ α * if r ≤ (s : ℝ) then 1 else 0) :=
      measurable_const.mul (measurable_const.ite measurableSet_Iic measurable_const)
    exact (h1.sub h2).pow_const 2
  have hprod_eq : ∫ p, ((Ht - Hs) p.1 p.2) ^ 2 ∂((timeMeasure 1).prod P) =
      ∫ r in (0 : ℝ)..1, gr r := by
    have hfn : (fun p : ℝ≥0 × SingleWienerSpace ↦ ((Ht - Hs) p.1 p.2) ^ 2) =
        fun p ↦ gr (p.1 : ℝ) := by
      ext p; simp [Ht, Hs, gr]
    have hm_prod : Measurable (fun p : ℝ≥0 × SingleWienerSpace ↦ gr (p.1 : ℝ)) :=
      hg_meas.comp (NNReal.continuous_coe.measurable.comp measurable_fst)
    have hint_prod : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ gr (p.1 : ℝ))
        ((timeMeasure 1).prod P) := by
      have : IsFiniteMeasure (timeMeasure 1) :=
        ⟨by rw [TauCeti.Probability.timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
      refine (integrable_const (((t : ℝ) ^ α + (s : ℝ) ^ α) ^ 2)).mono'
        hm_prod.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine sq_le_sq.mpr ?_
      have h1 : |(t : ℝ) ^ α * if (p.1 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0| ≤ (t : ℝ) ^ α := by
        split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg t.coe_nonneg _),
          Real.rpow_nonneg t.coe_nonneg]
      have h2 : |(s : ℝ) ^ α * if (p.1 : ℝ) ≤ (s : ℝ) then (1 : ℝ) else 0| ≤ (s : ℝ) ^ α := by
        split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg s.coe_nonneg _),
          Real.rpow_nonneg s.coe_nonneg]
      have hnn : 0 ≤ (t : ℝ) ^ α + (s : ℝ) ^ α :=
        add_nonneg (Real.rpow_nonneg t.coe_nonneg _) (Real.rpow_nonneg s.coe_nonneg _)
      rw [abs_of_nonneg hnn]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    rw [hfn, MeasureTheory.integral_prod _ hint_prod]
    simp only [integral_const, probReal_univ, one_smul]
    have hmap_eq : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure 1) =
        volume.restrict (Ioc (0 : ℝ) 1) := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply NNReal.continuous_coe.measurable hS,
        TauCeti.Probability.timeMeasure_apply 1 (NNReal.continuous_coe.measurable hS),
        Measure.restrict_apply hS]
      congr 1
      ext r
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨x, ⟨hxS, hx0, hx1⟩, rfl⟩
        exact ⟨hxS, hx0, hx1⟩
      · rintro ⟨hrS, hr0, hr1⟩
        exact ⟨⟨r, hr0.le⟩, ⟨hrS, hr0, hr1⟩, rfl⟩
    calc ∫ x : ℝ≥0, gr (x : ℝ) ∂timeMeasure 1
        = ∫ r : ℝ, gr r ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure 1)) :=
          (integral_map NNReal.continuous_coe.measurable.aemeasurable
            hg_meas.aestronglyMeasurable).symm
      _ = ∫ r in Ioc (0 : ℝ) 1, gr r := by rw [hmap_eq]
      _ = ∫ r in (0 : ℝ)..1, gr r := (intervalIntegral.integral_of_le zero_le_one).symm
  rw [hprod_eq]
  have hgr_int_all : IntervalIntegrable gr volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine (integrableOn_const (by simp) (C := ((t : ℝ) ^ α + (s : ℝ) ^ α) ^ 2)).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq.mpr ?_
    have h1 : |(t : ℝ) ^ α * if r ≤ (t : ℝ) then (1 : ℝ) else 0| ≤ (t : ℝ) ^ α := by
      split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg t.coe_nonneg _),
        Real.rpow_nonneg t.coe_nonneg]
    have h2 : |(s : ℝ) ^ α * if r ≤ (s : ℝ) then (1 : ℝ) else 0| ≤ (s : ℝ) ^ α := by
      split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg s.coe_nonneg _),
        Real.rpow_nonneg s.coe_nonneg]
    have hnn : 0 ≤ (t : ℝ) ^ α + (s : ℝ) ^ α :=
      add_nonneg (Real.rpow_nonneg t.coe_nonneg _) (Real.rpow_nonneg s.coe_nonneg _)
    rw [abs_of_nonneg hnn]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hst_r : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have ht1_r : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hs_mem : (s : ℝ) ∈ Set.uIcc 0 1 :=
    Set.mem_uIcc.mpr (Or.inl ⟨s.coe_nonneg, by exact_mod_cast hs1⟩)
  have ht_mem : (t : ℝ) ∈ Set.uIcc 0 1 := Set.mem_uIcc.mpr (Or.inl ⟨t.coe_nonneg, ht1_r⟩)
  have hi1 : IntervalIntegrable gr volume 0 (s : ℝ) :=
    hgr_int_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hs_mem)
  have hi2 : IntervalIntegrable gr volume (s : ℝ) (t : ℝ) :=
    hgr_int_all.mono_set (uIcc_subset_uIcc hs_mem ht_mem)
  have hi3 : IntervalIntegrable gr volume (t : ℝ) 1 :=
    hgr_int_all.mono_set (uIcc_subset_uIcc ht_mem Set.right_mem_uIcc)
  have hi12 : IntervalIntegrable gr volume 0 (t : ℝ) :=
    hgr_int_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc ht_mem)
  have hsplit : ∫ r in (0 : ℝ)..1, gr r =
      (∫ r in (0 : ℝ)..(s : ℝ), gr r) +
        (∫ r in (s : ℝ)..(t : ℝ), gr r) +
        (∫ r in (t : ℝ)..1, gr r) := by
    rw [(intervalIntegral.integral_add_adjacent_intervals hi12 hi3).symm,
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm]
  have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..(s : ℝ), gr r :=
    intervalIntegral.integral_nonneg s.coe_nonneg fun _ _ ↦ sq_nonneg _
  have hnn3 : 0 ≤ ∫ r in (t : ℝ)..1, gr r :=
    intervalIntegral.integral_nonneg ht1_r fun _ _ ↦ sq_nonneg _
  have hmid_eq : ∫ r in (s : ℝ)..(t : ℝ), gr r = ((t : ℝ) ^ (2 * α)) * (δ : ℝ) := by
    rw [intervalIntegral.integral_of_le hst_r]
    have hcongr : Set.EqOn gr (fun _ ↦ (t : ℝ) ^ (2 * α)) (Ioc (s : ℝ) (t : ℝ)) := by
      intro r hr
      dsimp only [gr]
      rw [ite_eq_left hr.2, ite_eq_right hr.1.not_ge, mul_one, mul_zero, sub_zero,
        ← Real.rpow_two, ← Real.rpow_mul t.coe_nonneg, mul_comm α 2]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hst_r, hts_eq, mul_comm]
  have hpow_ge : (1 / 2 : ℝ) ^ (2 * α) ≤ (t : ℝ) ^ (2 * α) :=
    Real.rpow_le_rpow (by norm_num) (by linarith [hs_eq, hst_r]) (by linarith)
  calc (1 / 2 : ℝ) ^ (2 * α) * (δ : ℝ)
      ≤ (t : ℝ) ^ (2 * α) * (δ : ℝ) := mul_le_mul_of_nonneg_right hpow_ge δ.coe_nonneg
    _ = ∫ r in (s : ℝ)..(t : ℝ), gr r := hmid_eq.symm
    _ ≤ ∫ r in (0 : ℝ)..1, gr r := by linarith [hsplit, hnn1, hnn3]

/-- Explicit `SingleWienerSpace` counterexample showing that the literal statement of `\eqref{rglo}`
(`main.tex:229–231`) fails for every $\alpha \in (0, 1/2)$ and every $p \ge 2$ when $T = 1$,
$X_0 = 0$, $\sigma \equiv 1$, and $n = 1$ (realized by $X^1_t = t^\alpha W_t$). -/
theorem not_eulerVolterra_literal_rglo_at_one {α p : ℝ}
    (hα_pos : 0 < α) (hα_hi : α < 1 / 2) (hp : 2 ≤ p) :
    ¬ ∃ C_p : ℝ, ∀ {X : ℝ≥0 → SingleWienerSpace → ℝ},
      IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener 1 α 1 0 (fun _ ↦ 1) X →
      ∀ s ≤ 1, ∀ t ≤ 1,
        ∫ ω, |X t ω - X s ω| ^ p ∂stdWienerInfinitePi ≤
          C_p * |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
  rintro ⟨C_p, hC⟩
  let ℱ := singleWienerFiltration
  let P := stdWienerInfinitePi
  let W := gluedWienerProcess
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall continuous_gluedWienerProcess
  let X_ex : ℝ≥0 → SingleWienerSpace → ℝ := fun t ω ↦ (t : ℝ) ^ α * W t ω
  have hX_pred : IsStronglyPredictable ℱ X_ex := by
    refine StronglyAdapted.isStronglyPredictable_of_continuous ?_ (fun ω ↦ ?_)
    · intro t
      exact ((hW.adapted t).const_mul ((t : ℝ) ^ α)).stronglyMeasurable
    · exact (NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
        (continuous_gluedWienerProcess ω)
  have hbi_one : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : SingleWienerSpace) ↦ (1 : ℝ)) :=
    brownianIntegrable_of_bound stronglyMeasurable_const (K := 1) fun _ _ ↦ by simp
  have hstep_ae : ∀ t : ℝ≥0, t ≤ 1 →
      hW.itoIntegral (fun s (_ : SingleWienerSpace) ↦ (t : ℝ) ^ α * if s ≤ t then 1 else 0) t =ᵐ[P]
        X_ex t := by
    intro t _
    have hbi_ind := singleWiener_det_step_bi 1 t
    have h1 := (hW.itoIntegral_const_mul_indist hc hbi_ind ((t : ℝ) ^ α)).ae_eq_eval t
    have h2 := (hW.itoIntegral_indicator_Iic_indist hc hbi_one t).ae_eq_eval t
    have h3 : hW.itoIntegral (fun (_ : ℝ≥0) (_ : SingleWienerSpace) ↦ (1 : ℝ)) t =ᵐ[P] W t :=
      (hW.itoIntegral_one_indist hc).ae_eq_eval t
    have hfun : (fun s (_ : SingleWienerSpace) ↦ (t : ℝ) ^ α * if s ≤ t then (1 : ℝ) else 0) =
        fun s ω ↦ (t : ℝ) ^ α * (1 * if s ≤ t then (1 : ℝ) else 0) := by
      ext s ω; ring
    have hfun2 : (fun s (_ : SingleWienerSpace) ↦ 1 * if s ≤ t then (1 : ℝ) else 0) =
        fun s (_ : SingleWienerSpace) ↦ if s ≤ t then (1 : ℝ) else 0 := by
      ext s ω; ring
    rw [hfun]
    rw [hfun2] at h1
    rw [min_eq_right le_rfl] at h2
    filter_upwards [h1, h2, h3] with ω ha hb hc'
    change hW.itoIntegral (fun s ω' ↦ (t : ℝ) ^ α * (1 * if s ≤ t then (1 : ℝ) else 0)) t ω =
      (t : ℝ) ^ α * W t ω
    rw [ha, hb, hc']
  have hmem_lp_all : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ≥0, t ≤ 1 → MemLp (X_ex t) (2 * k : ℕ) P := by
    intro k hk t ht
    have hint_bd : IntegrableOn (fun (_ : ℝ≥0) ↦ ((t : ℝ) ^ α) ^ 2) (Ioc 0 t) nnvolume :=
      integrableOn_const (by simp)
    have hmem_ito := hW.memLp_itoIntegral_two_mul_of_le hc hk
      (singleWiener_det_step_bi ((t : ℝ) ^ α) t)
      (fun _ _ ↦ memLp_const _)
      (fun s _ ↦ by
        refine (eLpNorm_const_toReal_le_disproof _ _).trans ?_
        split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg t.coe_nonneg _),
          Real.rpow_nonneg t.coe_nonneg])
      hint_bd
    exact hmem_ito.ae_eq (hstep_ae t ht)
  have hsol : IsEulerVolterraSolution ℱ P hW 1 α 1 0 (fun _ ↦ 1) X_ex := by
    refine ⟨hX_pred, fun t ht ↦ hmem_lp_all 1 le_rfl t ht, ?_, ?_⟩
    · refine ⟨1, fun t ht ↦ ?_⟩
      have he_ito := hW.eLpNorm_itoIntegral_two_mul_le_of_le hc le_rfl
        (singleWiener_det_step_bi ((t : ℝ) ^ α) t)
        (fun _ _ ↦ memLp_const _)
        (fun s _ ↦ by
          refine (eLpNorm_const_toReal_le_disproof _ _).trans ?_
          split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg t.coe_nonneg _),
            Real.rpow_nonneg t.coe_nonneg])
        (integrableOn_const (by simp) :
          IntegrableOn (fun (_ : ℝ≥0) ↦ ((t : ℝ) ^ α) ^ 2) (Ioc 0 t) nnvolume)
      rw [eLpNorm_congr_ae (hstep_ae t ht).symm]
      have ht_coe_le : (t : ℝ) ≤ 1 := by exact_mod_cast ht
      have hpow_le : (t : ℝ) ^ α ≤ 1 := Real.rpow_le_one t.coe_nonneg ht_coe_le hα_pos.le
      have hint_eq : ∫ (_ : ℝ≥0) in Ioc 0 t, ((t : ℝ) ^ α) ^ 2 ∂nnvolume =
          (t : ℝ) * ((t : ℝ) ^ α) ^ 2 := by
        rw [setIntegral_Ioc_nnvolume_eq_interval t measurable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hbd1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) *
          Real.sqrt ((t : ℝ) * ((t : ℝ) ^ α) ^ 2) ≤ 1 := by
        simp only [Nat.cast_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul, Real.sqrt_one]
        have hsq : ((t : ℝ) ^ α) ^ 2 ≤ 1 := by
          calc ((t : ℝ) ^ α) ^ 2 ≤ 1 ^ 2 :=
                pow_le_pow_left₀ (Real.rpow_nonneg t.coe_nonneg _) hpow_le 2
            _ = 1 := one_pow 2
        have hprod : (t : ℝ) * ((t : ℝ) ^ α) ^ 2 ≤ 1 := by
          calc (t : ℝ) * ((t : ℝ) ^ α) ^ 2 ≤ 1 * 1 :=
                mul_le_mul ht_coe_le hsq (sq_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        exact Real.sqrt_le_one.mpr hprod
      rw [show (2 * 1 : ℕ) = 2 by rfl] at he_ito
      exact he_ito.trans (by rw [hint_eq]; exact hbd1)
    · intro t ht
      have hK_pred : IsStronglyPredictable ℱ
          (fun s (_ : SingleWienerSpace) ↦ eulerVolterraKernel 1 α (t : ℝ) (s : ℝ) * (1 : ℝ)) :=
        (((measurable_eulerVolterraKernel 1 α (t : ℝ)).comp NNReal.continuous_coe.measurable).mul
          measurable_const |>.comp ℱ.measurable_fst_predictable).stronglyMeasurable
      have hcongr := (hW.itoIntegral_congr_indist hc (singleWiener_det_step_bi ((t : ℝ) ^ α) t)
        hK_pred (fun T' ↦ (euler_step1_kernel_ae_eq t ht α T').symm)).ae_eq_eval t
      filter_upwards [hstep_ae t ht, hcongr] with ω h1 h2
      rw [zero_add, ← h2, h1]
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge_disproof p
  let M_c : ℝ := max C_p 1
  have hMc_pos : 0 < M_c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpa_pos : 0 < p * α := mul_pos (by linarith) hα_pos
  let c₀ : ℝ := (1 / 2 : ℝ) ^ (p * α) / (2 * M_c)
  have hc₀_pos : 0 < c₀ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  let δr : ℝ := min (1 / 2) (c₀ ^ (1 / (p * α)))
  have hδr_pos : 0 < δr := lt_min (by norm_num) (Real.rpow_pos_of_pos hc₀_pos _)
  let δ : ℝ≥0 := ⟨δr, hδr_pos.le⟩
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  let s : ℝ≥0 := 1 / 2
  let t : ℝ≥0 := 1 / 2 + δ
  have hs1 : s ≤ 1 := by norm_num [s]
  have ht1 : t ≤ 1 := NNReal.coe_le_coe.mp (by
    change (1 / 2 : ℝ) + (δ : ℝ) ≤ 1
    linarith [show (δ : ℝ) ≤ 1 / 2 from hδ_le])
  have hdiff_mem : MemLp (fun ω ↦ X_ex t ω - X_ex s ω) (2 * k : ℕ) P :=
    (hmem_lp_all k hk t ht1).sub (hmem_lp_all k hk s hs1)
  have hlow := singleWiener_step_sq_lower s t δ hs1 ht1 (le_self_add)
    (by dsimp only [s, t]; push_cast; ring) (by norm_num [s]) hα_pos hstep_ae
  have hpow_low := Real.rpow_le_rpow (by positivity) hlow (by positivity : 0 ≤ p / 2)
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) δ.coe_nonneg,
    ← Real.rpow_mul (by norm_num), show 2 * α * (p / 2) = p * α by ring] at hpow_low
  have hint_lower : (1 / 2 : ℝ) ^ (p * α) * (δ : ℝ) ^ (p / 2) ≤
      ∫ ω, |X_ex t ω - X_ex s ω| ^ p ∂P :=
    hpow_low.trans (rpow_half_integral_sq_le_integral_rpow hdiff_mem hp hpk)
  have hint_upper : ∫ ω, |X_ex t ω - X_ex s ω| ^ p ∂P ≤
      C_p * |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) :=
    hC hsol s hs1 t ht1
  have hdt : |(t : ℝ) - (s : ℝ)| = (δ : ℝ) := by
    rw [show (t : ℝ) - (s : ℝ) = (δ : ℝ) by dsimp only [s, t]; push_cast; ring,
      abs_of_nonneg δ.coe_nonneg]
  rw [hdt] at hint_upper
  have hcomb : (1 / 2 : ℝ) ^ (p * α) * (δ : ℝ) ^ (p / 2) ≤
      M_c * (δ : ℝ) ^ (p * (α + 1 / 2)) := by
    refine hint_lower.trans (hint_upper.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg δ.coe_nonneg _)
  have hsplit_pow : (δ : ℝ) ^ (p * (α + 1 / 2)) =
      (δ : ℝ) ^ (p / 2) * (δ : ℝ) ^ (p * α) := by
    rw [← Real.rpow_add (show (0 : ℝ) < (δ : ℝ) from hδr_pos)]
    congr 1; ring
  rw [hsplit_pow, ← mul_assoc, mul_comm M_c _, mul_assoc] at hcomb
  have hδp2_pos : 0 < (δ : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos hδr_pos _
  have hcancel : (1 / 2 : ℝ) ^ (p * α) ≤ M_c * (δ : ℝ) ^ (p * α) :=
    le_of_mul_le_mul_left (by simpa only [mul_comm ((δ : ℝ) ^ (p / 2)) _] using hcomb) hδp2_pos
  have hδ_pow_le : (δ : ℝ) ^ (p * α) ≤ c₀ := by
    have h1 : (δ : ℝ) ≤ c₀ ^ (1 / (p * α)) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hδr_pos.le h1 hpa_pos.le
    rwa [← Real.rpow_mul hc₀_pos.le, one_div_mul_cancel hpa_pos.ne', Real.rpow_one] at h2
  have hbad : (1 / 2 : ℝ) ^ (p * α) ≤ (1 / 2 : ℝ) ^ (p * α) / 2 := by
    calc (1 / 2 : ℝ) ^ (p * α)
        ≤ M_c * (δ : ℝ) ^ (p * α) := hcancel
      _ ≤ M_c * c₀ := mul_le_mul_of_nonneg_left hδ_pow_le hMc_pos.le
      _ = (1 / 2 : ℝ) ^ (p * α) / 2 := by dsimp only [c₀]; field_simp [hMc_pos.ne']
  have hpos_lhs : 0 < (1 / 2 : ℝ) ^ (p * α) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- Uniform-in-`n` literal `\eqref{rglo}` (`main.tex:229–231`) fails on `SingleWienerSpace` for
every $\alpha \in (0, 1/2)$ and every $p \ge 2$. -/
theorem not_eulerVolterra_literal_rglo {α p : ℝ}
    (hα_pos : 0 < α) (hα_hi : α < 1 / 2) (hp : 2 ≤ p) :
    ¬ ∃ C_p : ℝ, ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → SingleWienerSpace → ℝ},
      IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n α 1 0 (fun _ ↦ 1) X →
      ∀ s ≤ 1, ∀ t ≤ 1,
        ∫ ω, |X t ω - X s ω| ^ p ∂stdWienerInfinitePi ≤
          C_p * |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
  rintro ⟨C_p, hC⟩
  exact not_eulerVolterra_literal_rglo_at_one hα_pos hα_hi hp ⟨C_p, fun hX ↦ hC Nat.one_pos hX⟩

/-- Universal literal statement of `\eqref{rglo}` (`main.tex:229–231`) across all probability
spaces and $\alpha \in (-1/2, 1/2)$ is false. -/
theorem not_forall_eulerVolterra_literal_rglo :
    ¬ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (_hW : IsFilteredPreBrownianReal ℱ W P)
      (_hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (α : ℝ) (_hα_lo : -(1 / 2 : ℝ) < α)
      (_hα_hi : α < 1 / 2) (T : ℝ≥0) (X₀ : ℝ) (L : ℝ≥0) (σ : ℝ → ℝ) (_hσ : LipschitzWith L σ)
      (p : ℝ) (_hp : 2 ≤ p),
      ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
        IsEulerVolterraSolution ℱ P _hW n α T X₀ σ X →
        ∀ s ≤ T, ∀ t ≤ T,
          ∫ ω, |X t ω - X s ω| ^ p ∂P ≤ C_p * |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
  intro h
  obtain ⟨C_p, _, hC⟩ := h SingleWienerSpace inferInstance singleWienerFiltration
    stdWienerInfinitePi gluedWienerProcess isFilteredPreBrownianReal_singleGluedWiener
    (.of_forall continuous_gluedWienerProcess) (1 / 4) (by norm_num) (by norm_num) 1 0 0
    (fun _ ↦ 1) (LipschitzWith.const' 1) 2 le_rfl
  exact not_eulerVolterra_literal_rglo (α := 1 / 4) (p := 2) (by norm_num) (by norm_num) le_rfl
    ⟨C_p, hC⟩

end

end

end Papers.arxiv_2203_02460
