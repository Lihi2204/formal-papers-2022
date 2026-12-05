module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Bounds for Optical WDM Channels with Peak Power
   Constraints", arXiv:2205.12193 (v1), https://arxiv.org/abs/2205.12193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12193.ChannelModel
public import Papers.arxiv_2205_12193.DiskEntropyPower

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Achievability Lower Bound for Optical WDM Channels with Peak Power Constraints

This module proves operational achievability of the analytical single-user lower bound
`wdmCapacityLowerBound P σ M c k` for the finite-memory cross-phase modulation (XPM) optical
wavelength-division multiplexing (WDM) interference channel under per-user symbolwise peak power
constraints and standard Lean axioms, without any sign restriction on the real XPM coupling array
`c : Fin K → Fin K → ℤ → ℝ`.

Building on the single-letter complex disk input and two-dimensional Shannon–Stam–Lieb entropy
power bound in `Papers.arxiv_2205_12193.DiskEntropyPower`, the proof completes two stages:
1. **Continuous Feinstein random coding on peak-bounded complex AWGN**:
   using the quadratic log-envelope of `awgnOutputPDF` (`abs_log_awgnOutputPDF_le`) and
   fourth-moment integrability of complex Gaussian noise, the single-letter information density
   `awgnInfoDensity` has expectation bounded below by the EPI rate expression
   (`integral_awgnInfoDensity_ge`) and finite variance. Chebyshev concentration on the joint
   product law combined with a likelihood-ratio change-of-measure bound and disk clamping yields
   non-asymptotic peak-power-bounded block codes over `n'` channel uses.
2. **Interior-block embedding into the `K`-user finite-memory-`M` WDM channel**:
   embedding user `k`'s `(n - 2 * M)`-symbol code into interior symbol times `M ≤ i < n - M` while
   all interferers `w ≠ k` transmit constant-amplitude symbols `√(P w)` makes the XPM phase
   deterministic and equal to `maxXPMPhaseSum P M c k` across all interior symbols, establishing
   `isAchievableWDMRateTuple_single_of_lt_lowerBound` and
   `pi_single_wdmCapacityLowerBound_mem_capacityRegion`.

## Main declarations

- `isAchievableWDMRateTuple_single_of_lt_lowerBound`,
  `pi_single_wdmCapacityLowerBound_mem_capacityRegion`.

## Source correspondence

In `SPPCom_2pages.tex` (Section 2):
-  and  (lower bound):
  `isAchievableWDMRateTuple_single_of_lt_lowerBound`,
  `pi_single_wdmCapacityLowerBound_mem_capacityRegion`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_12193

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

/-! ### Continuous Feinstein Random Coding on Peak-Bounded Complex AWGN -/

section ContinuousFeinsteinAWGN

private lemma isotropicGaussianPDF_complex_apply {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    isotropicGaussianPDF (σ ^ 2) w =
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [isotropicGaussianPDF_apply (sq_pos_of_pos hσ) w, Complex.finrank_real_complex,
    show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]

private lemma measurePreserving_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg)]

private lemma integrable_norm_pow_four_complexGaussian1D (σ : ℝ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ 4) (complexGaussian1D 0 (2 * σ ^ 2)) := by
  have hmem := memLp_id_complexGaussian1D 0 (2 * σ ^ 2) 4 (by norm_num)
  simpa [Real.rpow_natCast] using
    hmem.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)

private lemma integrable_sq_awgnInfoDensity {P_k σ : ℝ} (hPk : 0 < P_k) (hσ : 0 < σ)
    {g : ℂ} (hg : g ≠ 0) :
    Integrable (fun p : ℂ × ℂ ↦ (awgnInfoDensity g (Real.sqrt P_k) σ p.1 (g * p.1 + p.2)) ^ 2)
      ((diskMeasure (Real.sqrt P_k)).prod (complexGaussian1D 0 (2 * σ ^ 2))) := by
  obtain ⟨hR_in, hR_out⟩ := awgnOutRadius_pos hPk hg
  set R_in : ℝ := Real.sqrt P_k; set R_out : ℝ := ‖g‖ * R_in
  have := isProbabilityMeasure_diskMeasure hR_in
  set J₀ := (diskMeasure R_in).prod (complexGaussian1D 0 (2 * σ ^ 2))
  set q := awgnOutputPDF R_out σ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmeas_info : Measurable
      (fun p : ℂ × ℂ ↦ (awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2)) ^ 2) := by
    have hc1 : Continuous fun p : ℂ × ℂ ↦
        isotropicGaussianPDF (σ ^ 2) ((g * p.1 + p.2) - g * p.1) :=
      (contDiff_isotropicGaussianPDF (σ ^ 2) (k := 0)).continuous.comp
        (((continuous_const.mul continuous_fst).add continuous_snd).sub
          (continuous_const.mul continuous_fst))
    have hc2 : Continuous fun p : ℂ × ℂ ↦ q (g * p.1 + p.2) :=
      (continuous_awgnOutputPDF hR_out hσ).comp
        ((continuous_const.mul continuous_fst).add continuous_snd)
    have hlog := (hc1.div hc2 fun _ ↦ (awgnOutputPDF_pos hR_out hσ _).ne').log fun _ ↦
      (div_pos (isotropicGaussianPDF_pos (sq_pos_of_pos hσ) _)
        (awgnOutputPDF_pos hR_out hσ _)).ne'
    have hcont : Continuous fun p : ℂ × ℂ ↦ awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2) :=
      (hlog.div_const (Real.log 2)).congr fun p ↦ by
        dsimp only [Pi.div_apply, q]; rw [awgnInfoDensity_def, Real.logb]
    exact (hcont.pow 2).measurable
  let C₁ : ℝ := (2 * |Real.log (2 * Real.pi * σ ^ 2)| + 3 * R_out ^ 2 / σ ^ 2) / Real.log 2
  let C₂ : ℝ := (5 / (2 * σ ^ 2)) / Real.log 2
  have hw4_int₀ := integrable_norm_pow_four_complexGaussian1D σ
  have hw4_int : Integrable (fun p : ℂ × ℂ ↦ ‖p.2‖ ^ 4) J₀ :=
    ((measurePreserving_snd (μ := diskMeasure R_in)
      (ν := complexGaussian1D 0 (2 * σ ^ 2))).integrable_comp hw4_int₀.aestronglyMeasurable).mpr
      hw4_int₀
  have hmaj : Integrable (fun p : ℂ × ℂ ↦ 2 * C₁ ^ 2 + 2 * C₂ ^ 2 * ‖p.2‖ ^ 4) J₀ :=
    (integrable_const _).add (hw4_int.const_mul _)
  have hae_x : ∀ᵐ p : ℂ × ℂ ∂J₀, ‖p.1‖ ≤ R_in :=
    (measurePreserving_fst (μ := diskMeasure R_in)
      (ν := complexGaussian1D 0 (2 * σ ^ 2))).quasiMeasurePreserving.ae
      (ae_norm_le_diskMeasure R_in)
  refine ⟨hmeas_info.aestronglyMeasurable,
    HasFiniteIntegral.mono' hmaj.hasFiniteIntegral (hae_x.mono fun p hp ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hgx : ‖g * p.1‖ ≤ R_out :=
    (norm_mul g p.1).symm ▸ mul_le_mul_of_nonneg_left hp (norm_nonneg g)
  have hsum_sq : ‖g * p.1 + p.2‖ ^ 2 ≤ 2 * R_out ^ 2 + 2 * ‖p.2‖ ^ 2 := by
    have h2 : ‖g * p.1 + p.2‖ ^ 2 ≤ (R_out + ‖p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_left hgx ‖p.2‖)) 2
    nlinarith [sq_nonneg (R_out - ‖p.2‖)]
  have hlog_w : |Real.log (isotropicGaussianPDF (σ ^ 2) p.2)| ≤
      |Real.log (2 * Real.pi * σ ^ 2)| + ‖p.2‖ ^ 2 / (2 * σ ^ 2) := by
    rw [isotropicGaussianPDF_complex_apply hσ p.2,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, abs_le]
    exact ⟨by linarith [le_abs_self (Real.log (2 * Real.pi * σ ^ 2)),
        show -‖p.2‖ ^ 2 / (2 * σ ^ 2) = -(‖p.2‖ ^ 2 / (2 * σ ^ 2)) by ring],
      by linarith [neg_le_abs (Real.log (2 * Real.pi * σ ^ 2)),
        show -‖p.2‖ ^ 2 / (2 * σ ^ 2) = -(‖p.2‖ ^ 2 / (2 * σ ^ 2)) by ring,
        (by positivity : 0 ≤ ‖p.2‖ ^ 2 / (2 * σ ^ 2))]⟩
  have hlog_q := abs_log_awgnOutputPDF_le hR_out hσ (g * p.1 + p.2)
  have habs_info : |awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2)| ≤ C₁ + C₂ * ‖p.2‖ ^ 2 := by
    rw [awgnInfoDensity_def, add_sub_cancel_left, Real.logb,
      Real.log_div (isotropicGaussianPDF_pos (sq_pos_of_pos hσ) p.2).ne'
        (awgnOutputPDF_pos hR_out hσ _).ne',
      abs_div, abs_of_pos hlog2_pos, div_le_iff₀ hlog2_pos]
    have htri := abs_sub (Real.log (isotropicGaussianPDF (σ ^ 2) p.2))
      (Real.log (q (g * p.1 + p.2)))
    have hq2 : (‖g * p.1 + p.2‖ ^ 2 + R_out ^ 2) / σ ^ 2 ≤
        3 * R_out ^ 2 / σ ^ 2 + 2 * ‖p.2‖ ^ 2 / σ ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ)
    have hcomb : ‖p.2‖ ^ 2 / (2 * σ ^ 2) + 2 * ‖p.2‖ ^ 2 / σ ^ 2 =
        (5 / (2 * σ ^ 2)) * ‖p.2‖ ^ 2 := by field_simp [(sq_pos_of_pos hσ).ne']; ring
    have hrhs : (C₁ + C₂ * ‖p.2‖ ^ 2) * Real.log 2 =
        2 * |Real.log (2 * Real.pi * σ ^ 2)| + 3 * R_out ^ 2 / σ ^ 2 +
          (5 / (2 * σ ^ 2)) * ‖p.2‖ ^ 2 := by
      dsimp only [C₁, C₂]; field_simp [hlog2_pos.ne']
    linarith
  have hsq_le : (awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2)) ^ 2 ≤ (C₁ + C₂ * ‖p.2‖ ^ 2) ^ 2 :=
    sq_abs (awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2)) ▸
      pow_le_pow_left₀ (abs_nonneg _) habs_info 2
  nlinarith [sq_nonneg (C₁ - C₂ * ‖p.2‖ ^ 2), show (‖p.2‖ ^ 2) ^ 2 = ‖p.2‖ ^ 4 by ring]

private lemma map_pair_pi_of_ne {α : Type*} [MeasurableSpace α] {n : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun z : Fin n → α ↦ (z t₁, z t₂)) = μ.prod μ := by
  refine (Measure.prod_eq fun s u hs hu ↦ ?_).symm
  rw [Measure.map_apply ((measurable_pi_apply t₁).prodMk (measurable_pi_apply t₂)) (hs.prod hu)]
  let f : Fin n → Set α := fun j ↦ if j = t₁ then s else if j = t₂ then u else Set.univ
  have hpre : (fun z : Fin n → α ↦ (z t₁, z t₂)) ⁻¹' (s ×ˢ u) = Set.univ.pi f := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    refine ⟨fun ⟨h1, h2⟩ j ↦ ?_, fun hall ↦ ?_⟩
    · dsimp only [f]; split_ifs with hj1 hj2; exacts [hj1 ▸ h1, hj2 ▸ h2, trivial]
    · have h1 := hall t₁; have h2 := hall t₂
      dsimp only [f] at h1 h2; simp only [↓reduceIte, hne.symm] at h1 h2; exact ⟨h1, h2⟩
  rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
    ← Finset.mul_prod_erase (Finset.univ.erase t₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
  have hrest : ∏ x ∈ (Finset.univ.erase t₁).erase t₂, μ (f x) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by
      simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  rw [hrest, mul_one]; simp [f, hne.symm]

private lemma integral_pi_centered_sq {α : Type*} [MeasurableSpace α] {n : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun a ↦ (f a) ^ 2) μ) (hmean : ∫ a, f a ∂μ = 0) :
    Integrable (fun z : Fin n → α ↦ (∑ t : Fin n, f (z t)) ^ 2) (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ z : Fin n → α, (∑ t : Fin n, f (z t)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        (n : ℝ) * ∫ a, (f a) ^ 2 ∂μ := by
  set P := Measure.pi fun _ : Fin n ↦ μ
  have hpair : ∀ t₁ t₂ : Fin n, Integrable (fun z : Fin n → α ↦ f (z t₁) * f (z t₂)) P ∧
      (∫ z : Fin n → α, f (z t₁) * f (z t₂) ∂P) =
        if t₁ = t₂ then ∫ a, (f a) ^ 2 ∂μ else 0 := fun t₁ t₂ ↦ by
    by_cases h : t₁ = t₂
    · subst h; simp only [↓reduceIte, ← sq]
      have hmp := measurePreserving_eval (μ := fun _ : Fin n ↦ μ) t₁
      exact ⟨(hmp.integrable_comp hf2.aestronglyMeasurable).mpr hf2,
        measurePreserving_integral_comp hmp hf2.aestronglyMeasurable⟩
    · simp only [h, ↓reduceIte]
      have hmp : MeasurePreserving (fun z : Fin n → α ↦ (z t₁, z t₂)) P (μ.prod μ) :=
        ⟨(measurable_pi_apply t₁).prodMk (measurable_pi_apply t₂), map_pair_pi_of_ne μ h⟩
      have hprod_int : Integrable (fun p : α × α ↦ f p.1 * f p.2) (μ.prod μ) := hf.mul_prod hf
      refine ⟨(hmp.integrable_comp hprod_int.aestronglyMeasurable).mpr hprod_int, ?_⟩
      rw [measurePreserving_integral_comp hmp hprod_int.aestronglyMeasurable, integral_prod_mul,
        hmean, zero_mul]
  have hexp : (fun z : Fin n → α ↦ (∑ t : Fin n, f (z t)) ^ 2) =
      fun z : Fin n → α ↦ ∑ t₁ : Fin n, ∑ t₂ : Fin n, f (z t₁) * f (z t₂) := by
    ext z; rw [sq, Finset.sum_mul_sum]
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun t₁ _ ↦ integrable_finsetSum _ fun t₂ _ ↦ (hpair t₁ t₂).1, ?_⟩
  rw [integral_finsetSum _ fun t₁ _ ↦ integrable_finsetSum _ fun t₂ _ ↦ (hpair t₁ t₂).1]
  have hinner : ∀ t₁ : Fin n,
      (∫ z : Fin n → α, ∑ t₂ : Fin n, f (z t₁) * f (z t₂) ∂P) = ∫ a, (f a) ^ 2 ∂μ := fun t₁ ↦ by
    rw [integral_finsetSum _ fun t₂ _ ↦ (hpair t₁ t₂).1]; simp_rw [(hpair t₁ _).2]; simp
  simp_rw [hinner]; simp [Finset.sum_const, nsmul_eq_mul]

private def awgnThresholdSet (g : ℂ) (R_in σ : ℝ) (n' : ℕ) (τ : ℝ) :
    Set ((Fin n' → ℂ) × (Fin n' → ℂ)) :=
  {p | (2 : ℝ) ^ τ * ∏ t : Fin n', awgnOutputPDF (‖g‖ * R_in) σ (p.2 t) <
    ∏ t : Fin n', isotropicGaussianPDF (σ ^ 2) (p.2 t - g * p.1 t)}

private lemma measurableSet_awgnThresholdSet {g : ℂ} (hg : g ≠ 0) {R_in σ : ℝ}
    (hR : 0 < R_in) (hσ : 0 < σ) (n' : ℕ) (τ : ℝ) :
    MeasurableSet (awgnThresholdSet g R_in σ n' τ) := by
  have hR_out : 0 < ‖g‖ * R_in := mul_pos (norm_pos_iff.mpr hg) hR
  have hc_lhs : Continuous fun p : (Fin n' → ℂ) × (Fin n' → ℂ) ↦
      (2 : ℝ) ^ τ * ∏ t : Fin n', awgnOutputPDF (‖g‖ * R_in) σ (p.2 t) :=
    continuous_const.mul <| continuous_finsetProd _ fun t _ ↦
      (continuous_awgnOutputPDF hR_out hσ).comp ((continuous_apply t).comp continuous_snd)
  have hc_rhs : Continuous fun p : (Fin n' → ℂ) × (Fin n' → ℂ) ↦
      ∏ t : Fin n', isotropicGaussianPDF (σ ^ 2) (p.2 t - g * p.1 t) :=
    continuous_finsetProd _ fun t _ ↦
      (contDiff_isotropicGaussianPDF (σ ^ 2) (k := 0)).continuous.comp
        (((continuous_apply t).comp continuous_snd).sub
          (continuous_const.mul ((continuous_apply t).comp continuous_fst)))
  exact (isOpen_lt hc_lhs hc_rhs).measurableSet

private def selectFromList {L_msg n' : ℕ} (hL : 0 < L_msg)
    (A : Set ((Fin n' → ℂ) × (Fin n' → ℂ))) (c : Fin L_msg → Fin n' → ℂ) :
    List (Fin L_msg) → (Fin n' → ℂ) → Fin L_msg
  | [], _ => ⟨0, hL⟩
  | m :: ms, y => by
    classical
    exact if (c m, y) ∈ A ∧ ∀ m' : Fin L_msg, m' ≠ m → (c m', y) ∉ A then m
      else selectFromList hL A c ms y

private lemma measurable_selectFromList {L_msg n' : ℕ} (hL : 0 < L_msg)
    {A : Set ((Fin n' → ℂ) × (Fin n' → ℂ))} (hA : MeasurableSet A)
    (c : Fin L_msg → Fin n' → ℂ) :
    ∀ l : List (Fin L_msg), Measurable (selectFromList hL A c l)
  | [] => measurable_const
  | m :: ms => by
    classical
    have h1 : MeasurableSet {y : Fin n' → ℂ | (c m, y) ∈ A} :=
      hA.preimage (measurable_const.prodMk measurable_id)
    have h2 : MeasurableSet {y : Fin n' → ℂ | ∀ m' : Fin L_msg, m' ≠ m → (c m', y) ∉ A} := by
      have heq : {y : Fin n' → ℂ | ∀ m' : Fin L_msg, m' ≠ m → (c m', y) ∉ A} =
          ⋂ m' : Fin L_msg, {y : Fin n' → ℂ | m' ≠ m → (c m', y) ∈ Aᶜ} := by ext y; simp
      rw [heq]; refine MeasurableSet.iInter fun m' ↦ ?_
      by_cases hne : m' ≠ m
      · rw [show {y : Fin n' → ℂ | m' ≠ m → (c m', y) ∈ Aᶜ} = {y | (c m', y) ∈ Aᶜ}
          by ext y; simp [hne]]
        exact hA.compl.preimage (measurable_const.prodMk measurable_id)
      · rw [show {y : Fin n' → ℂ | m' ≠ m → (c m', y) ∈ Aᶜ} = Set.univ by ext y; simp [hne]]
        exact MeasurableSet.univ
    exact Measurable.ite (h1.inter h2) measurable_const (measurable_selectFromList hL hA c ms)

private lemma selectFromList_eq_of_unique {L_msg n' : ℕ} (hL : 0 < L_msg)
    (A : Set ((Fin n' → ℂ) × (Fin n' → ℂ))) (c : Fin L_msg → Fin n' → ℂ)
    {m : Fin L_msg} {y : Fin n' → ℂ}
    (huniq : (c m, y) ∈ A ∧ ∀ m' : Fin L_msg, m' ≠ m → (c m', y) ∉ A) :
    ∀ {l : List (Fin L_msg)}, m ∈ l → selectFromList hL A c l y = m
  | [], hm => nomatch hm
  | a :: ms, hm => by
    classical
    dsimp only [selectFromList]
    by_cases ham : a = m
    · subst ham; exact ite_eq_left_iff.mpr fun h ↦ absurd huniq h
    · have hnot : ¬ ((c a, y) ∈ A ∧ ∀ m' : Fin L_msg, m' ≠ a → (c m', y) ∉ A) :=
        fun ⟨_, hall⟩ ↦ hall m (Ne.symm ham) huniq.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact selectFromList_eq_of_unique hL A c huniq
        ((List.mem_cons.mp hm).resolve_left (Ne.symm ham))

private def clampDisk (r : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ r then z else 0

private lemma measurable_clampDisk (r : ℝ) : Measurable (clampDisk r) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id measurable_const

private lemma norm_sq_clampDisk_le {P_k : ℝ} (hPk : 0 ≤ P_k) (z : ℂ) :
    ‖clampDisk (Real.sqrt P_k) z‖ ^ 2 ≤ P_k := by
  dsimp only [clampDisk]; split_ifs with hz
  · exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans_eq (Real.sq_sqrt hPk)
  · simpa using hPk

private lemma map_clampDisk_diskMeasure (r : ℝ) :
    (diskMeasure r).map (clampDisk r) = diskMeasure r := by
  have hae : clampDisk r =ᵐ[diskMeasure r] id :=
    (ae_norm_le_diskMeasure r).mono fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  exact (Measure.map_congr hae).trans Measure.map_id

private lemma integral_measureReal_preimage_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    Integrable (fun a : α ↦ ν.real {b : β | (a, b) ∈ S}) μ ∧
      (∫ a : α, ν.real {b : β | (a, b) ∈ S} ∂μ) = (μ.prod ν).real S := by
  let ind : α × β → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hind_int : Integrable ind (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hS
  have hslice : ∀ a : α, (∫ b : β, ind (a, b) ∂ν) = ν.real {b : β | (a, b) ∈ S} := fun a ↦ by
    have hms_a : MeasurableSet {b : β | (a, b) ∈ S} := hS.preimage measurable_prodMk_left
    have hfun : (fun b : β ↦ ind (a, b)) = ({b : β | (a, b) ∈ S}).indicator fun _ ↦ (1 : ℝ) := by
      ext b; by_cases h : (a, b) ∈ S <;> simp [ind, h]
    rw [hfun, integral_indicator_const (1 : ℝ) hms_a, smul_eq_mul, mul_one]
  refine ⟨hind_int.integral_prod_left.congr (Eventually.of_forall hslice), ?_⟩
  simp_rw [← hslice]
  rw [← integral_prod ind hind_int, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]

private lemma exists_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {B : ℝ}
    (hle : ∫ ω, f ω ∂μ ≤ B) : ∃ ω : Ω, f ω ≤ B := by
  by_contra hall; push Not at hall
  have hg_int : Integrable (fun ω ↦ f ω - B) μ := hf.sub (integrable_const B)
  have hg_pos : ∀ ω, 0 < f ω - B := fun ω ↦ sub_pos.mpr (hall ω)
  have hg_zero : ∫ ω, (f ω - B) ∂μ = 0 := le_antisymm
    (by rw [integral_sub hf (integrable_const B), integral_const, probReal_univ, one_smul]
        linarith)
    (integral_nonneg fun ω ↦ (hg_pos ω).le)
  have hae : (fun ω ↦ f ω - B) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hg_pos ω).le) hg_int).mp hg_zero
  have : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  exact (hg_pos ω₀).ne' hω₀

/-- Non-asymptotic continuous Feinstein random-coding bound for peak-bounded complex AWGN. -/
private lemma exists_peakBounded_awgn_code {P_k σ : ℝ} (hPk : 0 < P_k) (hσ : 0 < σ)
    {g : ℂ} (hg : g ≠ 0) :
    ∃ (I_awgn V_awgn : ℝ),
      Real.logb 2 (1 + P_k / (2 * σ ^ 2 * Real.exp 1) * ‖g‖ ^ 2) ≤ I_awgn ∧
      0 ≤ V_awgn ∧
      ∀ {n' L_msg : ℕ}, 1 ≤ n' → 1 ≤ L_msg → ∀ {δ : ℝ}, 0 < δ →
        ∃ (enc : Fin L_msg → Fin n' → ℂ) (dec : (Fin n' → ℂ) → Fin L_msg),
          (∀ m : Fin L_msg, ∀ t : Fin n', ‖enc m t‖ ^ 2 ≤ P_k) ∧
          Measurable dec ∧
          ((L_msg : ℝ)⁻¹ * ∑ m : Fin L_msg,
            (Measure.pi fun _ : Fin n' ↦ complexGaussian1D 0 (2 * σ ^ 2)).real
              {w : Fin n' → ℂ | dec (fun t ↦ g * enc m t + w t) ≠ m}) ≤
            V_awgn / ((n' : ℝ) * δ ^ 2) +
              (L_msg : ℝ) * (2 : ℝ) ^ (-(n' : ℝ) * (I_awgn - δ)) := by
  obtain ⟨hR_in, hR_out⟩ := awgnOutRadius_pos hPk hg
  set R_in : ℝ := Real.sqrt P_k; set R_out : ℝ := ‖g‖ * R_in
  have := isProbabilityMeasure_diskMeasure hR_in
  set p_in := diskMeasure R_in; set ν₀ := complexGaussian1D 0 (2 * σ ^ 2); set J₀ := p_in.prod ν₀
  set q := awgnOutputPDF R_out σ
  set q_meas : Measure ℂ := volume.withDensity fun y ↦ ENNReal.ofReal (q y)
  have hq_prob_meas : IsProbabilityMeasure q_meas :=
    (isProbabilityDensity_awgnOutputPDF hR_out hσ).isProbabilityMeasure_withDensity
  let ι : ℂ × ℂ → ℝ := fun p ↦ awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2)
  obtain ⟨hι_int, hI_ge⟩ := integral_awgnInfoDensity_ge hPk hσ hg
  set I_awgn : ℝ := ∫ p : ℂ × ℂ, ι p ∂J₀
  have hι_sq := integrable_sq_awgnInfoDensity hPk hσ hg
  let g_cent : ℂ × ℂ → ℝ := fun p ↦ ι p - I_awgn
  have hg_int : Integrable g_cent J₀ := hι_int.sub (integrable_const I_awgn)
  have hg_sq : Integrable (fun p ↦ (g_cent p) ^ 2) J₀ := by
    have hexp : (fun p ↦ (g_cent p) ^ 2) = fun p ↦ (ι p) ^ 2 - (2 * I_awgn) * ι p + I_awgn ^ 2 :=
      funext fun p ↦ by dsimp only [g_cent]; ring
    exact hexp ▸ (hι_sq.sub (hι_int.const_mul _)).add (integrable_const _)
  have hg_mean : ∫ p, g_cent p ∂J₀ = 0 := by
    dsimp only [g_cent]
    rw [integral_sub hι_int (integrable_const I_awgn), integral_const, probReal_univ, one_smul,
      sub_self]
  set V_awgn : ℝ := ∫ p, (g_cent p) ^ 2 ∂J₀
  refine ⟨I_awgn, V_awgn, hI_ge, integral_nonneg fun _ ↦ sq_nonneg _,
    fun {n' L_msg} hn' hL_msg {δ} hδ ↦ ?_⟩
  set τ : ℝ := (n' : ℝ) * (I_awgn - δ)
  set A := awgnThresholdSet g R_in σ n' τ
  have hA_meas : MeasurableSet A := measurableSet_awgnThresholdSet hg hR_in hσ n' τ
  set p_n : Measure (Fin n' → ℂ) := Measure.pi fun _ : Fin n' ↦ p_in
  set ν_n : Measure (Fin n' → ℂ) := Measure.pi fun _ : Fin n' ↦ ν₀
  set q_n : Measure (Fin n' → ℂ) := Measure.pi fun _ : Fin n' ↦ q_meas
  set codeMeasure : Measure (Fin L_msg → Fin n' → ℂ) := Measure.pi fun _ : Fin L_msg ↦ p_n
  have hout_meas : Measurable (fun uw : (Fin n' → ℂ) × (Fin n' → ℂ) ↦
      fun t : Fin n' ↦ g * uw.1 t + uw.2 t) :=
    measurable_pi_iff.mpr fun t ↦
      ((measurable_const_mul g).comp ((measurable_pi_apply t).comp measurable_fst)).add
        ((measurable_pi_apply t).comp measurable_snd)
  -- 1. Chebyshev missed-detection bound on `p_n.prod ν_n`
  have hmiss_cheb : (p_n.prod ν_n).real
      {uw : (Fin n' → ℂ) × (Fin n' → ℂ) | (uw.1, fun t ↦ g * uw.1 t + uw.2 t) ∈ Aᶜ} ≤
        V_awgn / ((n' : ℝ) * δ ^ 2) := by
    have hmp_arrow := measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n')
      (fun _ ↦ p_in) (fun _ ↦ ν₀)
    have hS_meas : MeasurableSet {uw : (Fin n' → ℂ) × (Fin n' → ℂ) |
        (uw.1, fun t ↦ g * uw.1 t + uw.2 t) ∈ Aᶜ} :=
      hA_meas.compl.preimage (measurable_fst.prodMk hout_meas)
    rw [measureReal_def, ← hmp_arrow.measure_preimage hS_meas.nullMeasurableSet, ← measureReal_def]
    set S_J : Set (Fin n' → ℂ × ℂ) :=
      MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n') ⁻¹'
        {uw | (uw.1, fun t ↦ g * uw.1 t + uw.2 t) ∈ Aᶜ}
    have hSJ_meas : MeasurableSet S_J :=
      hS_meas.preimage (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n')).measurable
    obtain ⟨hvar_int, hvar_eq⟩ := integral_pi_centered_sq J₀ hg_int hg_sq hg_mean (n := n')
    have hn'_pos : (0 : ℝ) < n' := by exact_mod_cast hn'
    have hn'δ_pos : 0 < (n' : ℝ) * δ := mul_pos hn'_pos hδ
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpt : ∀ z : Fin n' → ℂ × ℂ,
        S_J.indicator (fun _ ↦ (1 : ℝ)) z * ((n' : ℝ) * δ) ^ 2 ≤
          (∑ t : Fin n', g_cent (z t)) ^ 2 := fun z ↦ by
      by_cases hz : z ∈ S_J
      · rw [Set.indicator_of_mem hz, one_mul]
        have hprod_le : (∏ t : Fin n', isotropicGaussianPDF (σ ^ 2)
            ((g * (z t).1 + (z t).2) - g * (z t).1)) ≤
            (2 : ℝ) ^ τ * ∏ t : Fin n', q (g * (z t).1 + (z t).2) := not_lt.mp hz
        have hq_prod_pos : 0 < ∏ t : Fin n', q (g * (z t).1 + (z t).2) :=
          Finset.prod_pos fun _ _ ↦ awgnOutputPDF_pos hR_out hσ _
        have hw_prod_pos : 0 < ∏ t : Fin n', isotropicGaussianPDF (σ ^ 2)
            ((g * (z t).1 + (z t).2) - g * (z t).1) :=
          Finset.prod_pos fun _ _ ↦ isotropicGaussianPDF_pos (sq_pos_of_pos hσ) _
        have hratio : (∏ t : Fin n', isotropicGaussianPDF (σ ^ 2)
            ((g * (z t).1 + (z t).2) - g * (z t).1)) /
            (∏ t : Fin n', q (g * (z t).1 + (z t).2)) ≤ (2 : ℝ) ^ τ :=
          (div_le_iff₀ hq_prod_pos).mpr (by linarith)
        have hlog := Real.log_le_log (div_pos hw_prod_pos hq_prod_pos) hratio
        rw [← Finset.prod_div_distrib,
          Real.log_prod fun _ _ ↦ (div_pos (isotropicGaussianPDF_pos (sq_pos_of_pos hσ) _)
            (awgnOutputPDF_pos hR_out hσ _)).ne', Real.log_rpow two_pos] at hlog
        have hdiv : (∑ t : Fin n', Real.log
            (isotropicGaussianPDF (σ ^ 2) ((g * (z t).1 + (z t).2) - g * (z t).1) /
              q (g * (z t).1 + (z t).2))) / Real.log 2 ≤ τ := (div_le_iff₀ hlog2_pos).mpr hlog
        rw [Finset.sum_div] at hdiv
        have hsum_le : (∑ t : Fin n', ι (z t)) ≤ τ :=
          (Finset.sum_congr rfl fun t _ ↦ by dsimp only [ι]; rw [awgnInfoDensity_def, Real.logb])
            |>.trans_le hdiv
        have hsum_cent : (∑ t : Fin n', g_cent (z t)) =
            (∑ t : Fin n', ι (z t)) - (n' : ℝ) * I_awgn := by
          dsimp only [g_cent]; simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hdiff : (n' : ℝ) * δ ≤ -(∑ t : Fin n', g_cent (z t)) := by
          rw [hsum_cent]; dsimp only [τ] at hsum_le; linarith
        nlinarith [mul_self_le_mul_self hn'δ_pos.le hdiff]
      · rw [Set.indicator_of_notMem hz, zero_mul]; exact sq_nonneg _
    have hint_le := integral_mono
      (((integrable_const (1 : ℝ)).indicator hSJ_meas).mul_const _) hvar_int hpt
    rw [integral_mul_const, integral_indicator_const (1 : ℝ) hSJ_meas, smul_eq_mul, mul_one,
      hvar_eq] at hint_le
    rw [le_div_iff₀ (mul_pos hn'_pos (sq_pos_of_pos hδ))]; nlinarith
  -- 2. Output product law `q_n` and false-alarm bound
  have hmap_qn : (p_n.prod ν_n).map
      (fun uw : (Fin n' → ℂ) × (Fin n' → ℂ) ↦ fun t : Fin n' ↦ g * uw.1 t + uw.2 t) = q_n := by
    have hmp_arrow := measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n')
      (fun _ ↦ p_in) (fun _ ↦ ν₀)
    rw [← hmp_arrow.map_eq,
      Measure.map_map hout_meas (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n')).measurable]
    have h1_meas : Measurable (fun p : ℂ × ℂ ↦ g * p.1 + p.2) :=
      ((measurable_const_mul g).comp measurable_fst).add measurable_snd
    have hcomp : ((fun uw : (Fin n' → ℂ) × (Fin n' → ℂ) ↦ fun t : Fin n' ↦ g * uw.1 t + uw.2 t) ∘
        MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n')) =
        fun z : Fin n' → ℂ × ℂ ↦ fun t : Fin n' ↦ (fun p : ℂ × ℂ ↦ g * p.1 + p.2) (z t) := rfl
    rw [hcomp, Measure.pi_map_pi fun _ ↦ h1_meas.aemeasurable]
    congr 1; funext _; exact map_awgnAdd_prod hg hR_in hσ
  have hfalse_u : ∀ u' : Fin n' → ℂ, q_n.real {y : Fin n' → ℂ | (u', y) ∈ A} ≤
      (2 : ℝ) ^ (-τ) := fun u' ↦ by
    let ft : Fin n' → ℂ → ℝ := fun t y_t ↦ isotropicGaussianPDF (σ ^ 2) (y_t - g * u' t) / q y_t
    have hft_int_val : ∀ t : Fin n', Integrable (ft t) q_meas ∧ ∫ y_t, ft t y_t ∂q_meas = 1 :=
        fun t ↦ by
      have hq_meas_f : Measurable q := (continuous_awgnOutputPDF hR_out hσ).measurable
      have hker_int : Integrable (fun y_t : ℂ ↦ isotropicGaussianPDF (σ ^ 2) (y_t - g * u' t))
          volume := (integrable_isotropicGaussianPDF (σ ^ 2)).comp_sub_right (g * u' t)
      have hint_qm : Integrable (ft t) q_meas := by
        rw [integrable_withDensity_iff hq_meas_f.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine hker_int.congr (Eventually.of_forall fun y_t ↦ ?_)
        dsimp only [ft, q, smul_eq_mul]
        have hqp := awgnOutputPDF_pos hR_out hσ y_t
        rw [ENNReal.toReal_ofReal hqp.le]; field_simp [hqp.ne']
      refine ⟨hint_qm, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul hq_meas_f.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hcongr : ∀ y_t : ℂ, (ENNReal.ofReal (q y_t)).toReal • ft t y_t =
          isotropicGaussianPDF (σ ^ 2) (y_t - g * u' t) := fun y_t ↦ by
        dsimp only [ft, q, smul_eq_mul]
        have hqp := awgnOutputPDF_pos hR_out hσ y_t
        rw [ENNReal.toReal_ofReal hqp.le, mul_div_cancel₀ _ hqp.ne']
      simp_rw [hcongr]
      rw [integral_sub_right_eq_self, integral_isotropicGaussianPDF (sq_pos_of_pos hσ)]
    have hprod_int : Integrable (fun y : Fin n' → ℂ ↦ ∏ t : Fin n', ft t (y t)) q_n :=
      Integrable.fintype_prod fun t ↦ (hft_int_val t).1
    have hprod_val : (∫ y : Fin n' → ℂ, (∏ t : Fin n', ft t (y t)) ∂q_n) = 1 := by
      rw [integral_fintype_prod_eq_prod]; simp_rw [(hft_int_val _).2]; simp
    set Au' : Set (Fin n' → ℂ) := {y : Fin n' → ℂ | (u', y) ∈ A}
    have hAu'_meas : MeasurableSet Au' := hA_meas.preimage (measurable_const.prodMk measurable_id)
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-τ) := Real.rpow_nonneg zero_le_two (-τ)
    have hpt : ∀ y : Fin n' → ℂ,
        Au'.indicator (fun _ ↦ (1 : ℝ)) y ≤ (2 : ℝ) ^ (-τ) * ∏ t : Fin n', ft t (y t) := fun y ↦ by
      by_cases hy : y ∈ Au'
      · rw [Set.indicator_of_mem hy]
        have hlt : (2 : ℝ) ^ τ * ∏ t : Fin n', q (y t) <
            ∏ t : Fin n', isotropicGaussianPDF (σ ^ 2) (y t - g * u' t) := hy
        have hq_pos : 0 < ∏ t : Fin n', q (y t) :=
          Finset.prod_pos fun t _ ↦ awgnOutputPDF_pos hR_out hσ (y t)
        have h1 : (2 : ℝ) ^ τ ≤ ∏ t : Fin n', ft t (y t) := by
          dsimp only [ft]; rw [Finset.prod_div_distrib, le_div_iff₀ hq_pos]; exact hlt.le
        have hmul := mul_le_mul_of_nonneg_left h1 h2nn
        rwa [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero] at hmul
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg h2nn (Finset.prod_nonneg fun _ _ ↦
          div_nonneg (isotropicGaussianPDF_nonneg _ _) (awgnOutputPDF_pos hR_out hσ _).le)
    have hint_le := integral_mono ((integrable_const (1 : ℝ)).indicator hAu'_meas)
      (hprod_int.const_mul _) hpt
    rwa [integral_indicator_const (1 : ℝ) hAu'_meas, smul_eq_mul, mul_one,
      integral_const_mul, hprod_val, mul_one] at hint_le
  -- 3. Random-coding union bound and expectation over `codeMeasure`
  let decFn : (Fin L_msg → Fin n' → ℂ) → (Fin n' → ℂ) → Fin L_msg :=
    fun c ↦ selectFromList hL_msg A c (List.finRange L_msg)
  let missFn : Fin L_msg → (Fin L_msg → Fin n' → ℂ) → ℝ := fun m c ↦
    ν_n.real {w : Fin n' → ℂ | (c m, fun t ↦ g * c m t + w t) ∈ Aᶜ}
  let faFn : Fin L_msg → Fin L_msg → (Fin L_msg → Fin n' → ℂ) → ℝ := fun m m' c ↦
    ν_n.real {w : Fin n' → ℂ | (c m', fun t ↦ g * c m t + w t) ∈ A}
  let upperErr : (Fin L_msg → Fin n' → ℂ) → ℝ := fun c ↦
    (L_msg : ℝ)⁻¹ * ∑ m : Fin L_msg, (missFn m c + ∑ m' ∈ Finset.univ.erase m, faFn m m' c)
  have hdec_union : ∀ (c : Fin L_msg → Fin n' → ℂ) (m : Fin L_msg),
      ν_n.real {w : Fin n' → ℂ | decFn c (fun t ↦ g * c m t + w t) ≠ m} ≤
        missFn m c + ∑ m' ∈ Finset.univ.erase m, faFn m m' c := fun c m ↦ by
    have hsub : {w : Fin n' → ℂ | decFn c (fun t ↦ g * c m t + w t) ≠ m} ⊆
        {w : Fin n' → ℂ | (c m, fun t ↦ g * c m t + w t) ∈ Aᶜ} ∪
          ⋃ m' ∈ Finset.univ.erase m, {w : Fin n' → ℂ | (c m', fun t ↦ g * c m t + w t) ∈ A} := by
      intro w hw
      by_cases hcm : (c m, fun t ↦ g * c m t + w t) ∈ A
      · right; rw [Set.mem_iUnion₂]; by_contra hno; push Not at hno
        have huniq : (c m, fun t ↦ g * c m t + w t) ∈ A ∧
            ∀ m' : Fin L_msg, m' ≠ m → (c m', fun t ↦ g * c m t + w t) ∉ A :=
          ⟨hcm, fun m' hne ↦ hno m' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩)⟩
        exact hw (selectFromList_eq_of_unique hL_msg A c huniq (List.mem_finRange m))
      · left; exact hcm
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_biUnion_finset_le _ _) _))
  have hmiss_int_le : ∀ m : Fin L_msg, Integrable (missFn m) codeMeasure ∧
      (∫ c, missFn m c ∂codeMeasure) ≤ V_awgn / ((n' : ℝ) * δ ^ 2) := fun m ↦ by
    have hS_meas := hA_meas.compl.preimage (measurable_fst.prodMk hout_meas)
    obtain ⟨h1_int, h1_eq⟩ := integral_measureReal_preimage_prod p_n ν_n hS_meas
    have hmp_m := measurePreserving_eval (μ := fun _ : Fin L_msg ↦ p_n) m
    refine ⟨(hmp_m.integrable_comp h1_int.aestronglyMeasurable).mpr h1_int, ?_⟩
    exact ((measurePreserving_integral_comp hmp_m h1_int.aestronglyMeasurable).trans h1_eq).trans_le
      hmiss_cheb
  have hfa_int_le : ∀ (m : Fin L_msg), ∀ m' ∈ Finset.univ.erase m,
      Integrable (faFn m m') codeMeasure ∧
      (∫ c, faFn m m' c ∂codeMeasure) ≤ (2 : ℝ) ^ (-τ) := fun m m' hm' ↦ by
    have hmp : MeasurePreserving (fun c : Fin L_msg → Fin n' → ℂ ↦ (c m', c m))
        codeMeasure (p_n.prod p_n) :=
      ⟨(measurable_pi_apply m').prodMk (measurable_pi_apply m),
        map_pair_pi_of_ne p_n (Finset.mem_erase.mp hm').1⟩
    have hS2_meas : MeasurableSet
        {p : ((Fin n' → ℂ) × (Fin n' → ℂ)) × (Fin n' → ℂ) |
          (p.1.1, fun t ↦ g * p.1.2 t + p.2 t) ∈ A} :=
      hA_meas.preimage ((measurable_fst.comp measurable_fst).prodMk
        (hout_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    obtain ⟨hpair_int, _⟩ := integral_measureReal_preimage_prod (p_n.prod p_n) ν_n hS2_meas
    refine ⟨(hmp.integrable_comp hpair_int.aestronglyMeasurable).mpr hpair_int, ?_⟩
    have hcomp_eq : (∫ c, faFn m m' c ∂codeMeasure) =
        ∫ u' : Fin n' → ℂ, (∫ u : Fin n' → ℂ,
          ν_n.real {w | (u', fun t ↦ g * u t + w t) ∈ A} ∂p_n) ∂p_n :=
      (measurePreserving_integral_comp hmp hpair_int.aestronglyMeasurable).trans
        (integral_prod _ hpair_int)
    rw [hcomp_eq]
    have hinner_le : ∀ u' : Fin n' → ℂ,
        (∫ u : Fin n' → ℂ, ν_n.real {w | (u', fun t ↦ g * u t + w t) ∈ A} ∂p_n) ≤
          (2 : ℝ) ^ (-τ) := fun u' ↦ by
      have hSu'_meas : MeasurableSet
          {uw : (Fin n' → ℂ) × (Fin n' → ℂ) | (u', fun t ↦ g * uw.1 t + uw.2 t) ∈ A} :=
        hA_meas.preimage ((measurable_const : Measurable fun _ : (Fin n' → ℂ) × (Fin n' → ℂ) ↦ u')
          |>.prodMk hout_meas)
      obtain ⟨_, hu'_eq⟩ := integral_measureReal_preimage_prod p_n ν_n hSu'_meas
      have hAu'_meas : MeasurableSet {y : Fin n' → ℂ | (u', y) ∈ A} :=
        hA_meas.preimage (measurable_const.prodMk measurable_id)
      have hqn_eq : (p_n.prod ν_n).real {uw | (u', fun t ↦ g * uw.1 t + uw.2 t) ∈ A} =
          q_n.real {y | (u', y) ∈ A} := by
        rw [measureReal_def, measureReal_def, ← hmap_qn, Measure.map_apply hout_meas hAu'_meas]
        rfl
      have hu'_eq' : (∫ u : Fin n' → ℂ, ν_n.real {w | (u', fun t ↦ g * u t + w t) ∈ A} ∂p_n) =
          (p_n.prod ν_n).real {uw | (u', fun t ↦ g * uw.1 t + uw.2 t) ∈ A} := hu'_eq
      exact (hu'_eq'.trans hqn_eq).trans_le (hfalse_u u')
    simpa [probReal_univ] using
      integral_mono hpair_int.integral_prod_left (integrable_const _) hinner_le
  have hterm_int : ∀ m : Fin L_msg,
      Integrable (fun c ↦ missFn m c + ∑ m' ∈ Finset.univ.erase m, faFn m m' c) codeMeasure :=
    fun m ↦ (hmiss_int_le m).1.add (integrable_finsetSum _ fun m' hm' ↦ (hfa_int_le m m' hm').1)
  have hupper_int : Integrable upperErr codeMeasure :=
    (integrable_finsetSum _ fun m _ ↦ hterm_int m).const_mul (L_msg : ℝ)⁻¹
  have hupper_exp : ∫ c, upperErr c ∂codeMeasure ≤
      V_awgn / ((n' : ℝ) * δ ^ 2) + (L_msg : ℝ) * (2 : ℝ) ^ (-τ) := by
    dsimp only [upperErr]
    rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hterm_int m]
    have hm_bound : ∀ m : Fin L_msg,
        (∫ c, (missFn m c + ∑ m' ∈ Finset.univ.erase m, faFn m m' c) ∂codeMeasure) ≤
          V_awgn / ((n' : ℝ) * δ ^ 2) + (L_msg : ℝ) * (2 : ℝ) ^ (-τ) := fun m ↦ by
      rw [integral_add (hmiss_int_le m).1
        (integrable_finsetSum _ fun m' hm' ↦ (hfa_int_le m m' hm').1),
        integral_finsetSum _ fun m' hm' ↦ (hfa_int_le m m' hm').1]
      have hsum_fa : (∑ m' ∈ Finset.univ.erase m, ∫ c, faFn m m' c ∂codeMeasure) ≤
          (L_msg : ℝ) * (2 : ℝ) ^ (-τ) :=
        (Finset.sum_le_sum fun m' hm' ↦ (hfa_int_le m m' hm').2).trans <|
          (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * (2 : ℝ) ^ (-τ)).trans <|
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast
                (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin L_msg))
              (Real.rpow_nonneg zero_le_two (-τ))
      linarith [(hmiss_int_le m).2]
    have hsum_m : (∑ m : Fin L_msg,
        ∫ c, (missFn m c + ∑ m' ∈ Finset.univ.erase m, faFn m m' c) ∂codeMeasure) ≤
        (L_msg : ℝ) * (V_awgn / ((n' : ℝ) * δ ^ 2) + (L_msg : ℝ) * (2 : ℝ) ^ (-τ)) :=
      (Finset.sum_le_sum fun m _ ↦ hm_bound m).trans_eq <| by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hL_pos : (0 : ℝ) < L_msg := by exact_mod_cast hL_msg
    exact (mul_le_mul_of_nonneg_left hsum_m (inv_nonneg.mpr hL_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hL_pos.ne' _)
  -- 4. Push through disk clamping so peak power holds everywhere pointwise
  let clampCode : (Fin L_msg → Fin n' → ℂ) → (Fin L_msg → Fin n' → ℂ) :=
    fun c m t ↦ clampDisk R_in (c m t)
  have hmeas_clampVec : Measurable (fun u : Fin n' → ℂ ↦ fun t : Fin n' ↦ clampDisk R_in (u t)) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_clampDisk R_in).comp (measurable_pi_apply t)
  have hmp_clamp : MeasurePreserving clampCode codeMeasure codeMeasure := by
    refine ⟨measurable_pi_iff.mpr fun m ↦ hmeas_clampVec.comp (measurable_pi_apply m), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ hmeas_clampVec.aemeasurable]
    congr 1; funext _
    rw [Measure.pi_map_pi fun _ ↦ (measurable_clampDisk R_in).aemeasurable]
    congr 1; funext _; exact map_clampDisk_diskMeasure R_in
  have hclamp_int : Integrable (upperErr ∘ clampCode) codeMeasure :=
    (hmp_clamp.integrable_comp hupper_int.aestronglyMeasurable).mpr hupper_int
  have hclamp_exp : ∫ c, (upperErr ∘ clampCode) c ∂codeMeasure ≤
      V_awgn / ((n' : ℝ) * δ ^ 2) + (L_msg : ℝ) * (2 : ℝ) ^ (-τ) := by
    rw [Function.comp_def,
      measurePreserving_integral_comp hmp_clamp hupper_int.aestronglyMeasurable]
    exact hupper_exp
  obtain ⟨c₀, hc₀⟩ := exists_le_of_integral_le hclamp_int hclamp_exp
  set c₁ := clampCode c₀
  refine ⟨c₁, decFn c₁, fun m t ↦ norm_sq_clampDisk_le hPk.le (c₀ m t),
    measurable_selectFromList hL_msg hA_meas c₁ (List.finRange L_msg), ?_⟩
  have herr_le : ((L_msg : ℝ)⁻¹ * ∑ m : Fin L_msg,
      ν_n.real {w | decFn c₁ (fun t ↦ g * c₁ m t + w t) ≠ m}) ≤ upperErr c₁ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hdec_union c₁ m) (by positivity)
  simpa only [τ, neg_mul] using herr_le.trans hc₀

end ContinuousFeinsteinAWGN

/-! ### Stage 3: Interior-Block Embedding into the `K`-User Finite-Memory-`M` WDM Channel -/

section WDMChannelEmbedding

private lemma map_interiorSlice_pi {n M n' : ℕ} (hn : M + n' ≤ n) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin n ↦ μ).map
      (fun η : Fin n → ℂ ↦ fun t : Fin n' ↦ η ⟨M + t.1, by omega⟩) =
      Measure.pi fun _ : Fin n' ↦ μ := by
  let idx : Fin n' → Fin n := fun t ↦ ⟨M + t.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun t₁ t₂ h ↦ by
    have hv := congrArg Fin.val h; exact Fin.ext (by dsimp [idx] at hv; omega)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (idx t))
    (MeasurableSet.univ_pi hs)]
  let s_ext : Fin n → Set ℂ := fun i ↦
    if hi : M ≤ i.1 ∧ i.1 < M + n' then s ⟨i.1 - M, by omega⟩ else Set.univ
  have hpre : (fun η : Fin n → ℂ ↦ fun t : Fin n' ↦ η (idx t)) ⁻¹' Set.univ.pi s =
      Set.univ.pi s_ext := by
    ext η; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h i ↦ ?_, fun h t ↦ ?_⟩
    · dsimp only [s_ext]; split_ifs with hi
      · have hidx : idx ⟨i.1 - M, by omega⟩ = i := Fin.ext (by dsimp [idx]; omega)
        simpa [hidx] using h ⟨i.1 - M, by omega⟩
      · trivial
    · have hi : M ≤ (idx t).1 ∧ (idx t).1 < M + n' := by dsimp [idx]; omega
      have h1 := h (idx t); dsimp only [s_ext] at h1
      rw [dite_eq_left_of_eq_true (eq_true hi)] at h1
      rwa [show (⟨(idx t).1 - M, by omega⟩ : Fin n') = t from Fin.ext (by dsimp [idx]; omega)] at h1
  rw [hpre, Measure.pi_pi]
  let imgSet : Finset (Fin n) := Finset.univ.map ⟨idx, hidx_inj⟩
  have hprod_sub : ∏ i ∈ imgSet, μ (s_ext i) = ∏ i : Fin n, μ (s_ext i) :=
    Finset.prod_subset (Finset.subset_univ imgSet) fun i _ hnot ↦ by
      have hni : ¬ (M ≤ i.1 ∧ i.1 < M + n') := fun hi ↦ hnot <| Finset.mem_map.mpr
        ⟨⟨i.1 - M, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [idx]; omega)⟩
      dsimp only [s_ext]; rw [dite_eq_right_of_eq_false (eq_false hni), measure_univ]
  rw [← hprod_sub, Finset.prod_map]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hi : M ≤ (idx t).1 ∧ (idx t).1 < M + n' := by dsimp [idx]; omega
  dsimp only [Function.Embedding.coeFn_mk, s_ext]
  rw [dite_eq_left_of_eq_true (eq_true hi),
    show (⟨(idx t).1 - M, by omega⟩ : Fin n') = t from Fin.ext (by dsimp [idx]; omega)]

/-- **Single-user WDM achievability theorem**: for nonnegative peak power budgets `0 ≤ P w`,
positive noise standard deviation `0 < σ k`, memory length `M`, and *any* real XPM coupling array
`c : Fin K → Fin K → ℤ → ℝ` (with no sign restriction), every rate `0 ≤ r < wdmCapacityLowerBound`
is operationally achievable by user `k` via the single-user rate tuple `Pi.single k r`. -/
theorem isAchievableWDMRateTuple_single_of_lt_lowerBound {K : ℕ}
    {P σ : Fin K → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < wdmCapacityLowerBound P σ M c k) :
    IsAchievableWDMRateTuple P σ M c (Pi.single k r) := by
  have hPk_pos : 0 < P k := by
    rcases eq_or_lt_of_le (hP k) with h0 | hpos
    · exfalso; rw [wdmCapacityLowerBound_def, ← h0] at hr; simp at hr; linarith
    · exact hpos
  let g_k : ℂ := 1 + Complex.I * (maxXPMPhaseSum P M c k : ℂ)
  have hgk_re : g_k.re = 1 := by simp [g_k]
  have hgk_im : g_k.im = maxXPMPhaseSum P M c k := by simp [g_k]
  have hgk_ne : g_k ≠ 0 := fun h ↦ one_ne_zero (hgk_re ▸ congrArg Complex.re h)
  have hgk_norm_sq : ‖g_k‖ ^ 2 = 1 + (maxXPMPhaseSum P M c k) ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq, hgk_re, hgk_im]; ring
  obtain ⟨I_awgn, V_awgn, hI_ge, _, hawgn_code⟩ :=
    exists_peakBounded_awgn_code hPk_pos hσk hgk_ne
  have hr_lt_I : r < I_awgn := hr.trans_le (by rwa [wdmCapacityLowerBound_def, ← hgk_norm_sq])
  set δ : ℝ := (I_awgn - r) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hI_sub_δ : I_awgn - δ = r + δ := by dsimp only [δ]; ring
  let L : ℕ → Fin K → ℕ := fun n v ↦
    if v = k then max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊ else 1
  have hL_ge1 : ∀ n v, 1 ≤ L n v := fun n v ↦ by
    dsimp only [L]; split_ifs; exacts [le_max_left 1 _, le_rfl]
  have hL_other : ∀ n w, w ≠ k → L n w = 1 := fun n w hwk ↦ by simp [L, hwk]
  have hLk_upper : ∀ n, (L n k : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * r) := fun n ↦ by
    have hpow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hr0)
    have hceil_lt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * r))
    dsimp only [L]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hrate_ev : ∀ᶠ n in Filter.atTop, ∀ v : Fin K,
      1 ≤ L n v ∧ (Pi.single k r : Fin K → ℝ) v ≤ Real.logb 2 (L n v) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn v
    refine ⟨hL_ge1 n v, ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hvk : v = k
    · subst hvk; rw [Pi.single_eq_same]
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (L n v : ℝ) := by
        dsimp only [L]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos two_pos _) hpow_le
      rw [Real.log_rpow two_pos] at hlog_le
      have hlogb_le : (n : ℝ) * r ≤ Real.logb 2 (L n v) :=
        (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog_le
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    · rw [Pi.single_eq_of_ne hvk, hL_other n v hvk, Nat.cast_one, Real.logb_one, zero_div]
  have hex_wdm : ∀ n : ℕ, 1 ≤ n → ∃ code : WDMBlockCode K n P (L n),
      2 * M < n → jointAvgError σ M c code ≤
        V_awgn / (((n - 2 * M : ℕ) : ℝ) * δ ^ 2) +
          2 * (2 : ℝ) ^ (2 * (M : ℝ) * (r + δ)) * ((2 : ℝ) ^ (-δ)) ^ n := fun n _ ↦ by
    by_cases hnM : 2 * M < n
    · set n' : ℕ := n - 2 * M
      obtain ⟨enc_k, dec_k, hpeak_k, hmeas_k, herr_k⟩ :=
        hawgn_code (by dsimp [n']; omega : 1 ≤ n') (hL_ge1 n k) hδ
      let code : WDMBlockCode K n P (L n) :=
        { encoder := fun v m i ↦
            if hvk : v = k then
              if hi : M ≤ i.1 ∧ i.1 < M + n' then enc_k (hvk ▸ m) ⟨i.1 - M, by omega⟩ else 0
            else ((Real.sqrt (P v) : ℝ) : ℂ)
          peak_le := fun v m i ↦ by
            split_ifs with hvk hi
            · subst hvk; exact hpeak_k m ⟨i.1 - M, by omega⟩
            · subst hvk; simpa using hP v
            · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hP v)]
          decoder := fun v y ↦
            if hvk : v = k then hvk ▸ dec_k (fun t : Fin n' ↦ y ⟨M + t.1, by omega⟩)
            else ⟨0, hL_ge1 n v⟩
          measurable_decoder := fun v ↦ by
            by_cases hvk : v = k
            · subst hvk; simp only [↓reduceDIte]
              exact hmeas_k.comp (measurable_pi_iff.mpr fun t ↦
                measurable_pi_apply (⟨M + t.1, by omega⟩ : Fin n))
            · simp only [hvk, ↓reduceDIte]; exact measurable_const }
      refine ⟨code, fun _ ↦ ?_⟩
      rw [jointAvgError_eq_userAvgError_of_other_eq_one σ M c code k (hL_other n), userAvgError_def]
      let idx : Fin n' → Fin n := fun t ↦ ⟨M + t.1, by omega⟩
      have hout_eq : ∀ ω : (∀ v : Fin K, Fin (L n v)) × (Fin K → Fin n → ℂ),
          code.decoder k (wdmCodeUserOutput M c code k ω) =
            dec_k (fun t : Fin n' ↦ g_k * enc_k (ω.1 k) t + ω.2 k (idx t)) := fun ω ↦ by
        have hdec : ∀ y : Fin n → ℂ, code.decoder k y = dec_k (fun t : Fin n' ↦ y (idx t)) :=
          fun y ↦ by dsimp only [code, idx]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        rw [hdec]; congr 1; ext t; rw [wdmCodeUserOutput_apply]
        have hinterf : ∀ w : Fin K, w ≠ k → ∀ j : Fin n, ‖code.encoder w (ω.1 w) j‖ ^ 2 = P w :=
          fun w hwk _ ↦ by
            dsimp only [code]
            rw [dite_eq_right_of_eq_false (eq_false hwk), Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hP w)]
        have hgain : xpmGain M c (fun v ↦ code.encoder v (ω.1 v)) k (idx t) = g_k := by
          rw [xpmGain_def, xpmPhase_eq_maxXPMPhaseSum_of_interior
            (by dsimp [idx]; omega) (by dsimp [idx]; omega) hinterf]
        have henc : code.encoder k (ω.1 k) (idx t) = enc_k (ω.1 k) t := by
          have hi : M ≤ (idx t).1 ∧ (idx t).1 < M + n' := by dsimp [idx]; omega
          dsimp only [code]
          rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hi)]
          exact congrArg (enc_k (ω.1 k)) (Fin.ext (by dsimp [idx]; omega))
        rw [hgain, henc, mul_comm]
      let proj : ((∀ v : Fin K, Fin (L n v)) × (Fin K → Fin n → ℂ)) →
          Fin (L n k) × (Fin n' → ℂ) := fun ω ↦ (ω.1 k, fun t : Fin n' ↦ ω.2 k (idx t))
      have hproj_meas : Measurable proj :=
        ((measurable_pi_apply k).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun t ↦
            (measurable_pi_apply (idx t)).comp ((measurable_pi_apply k).comp measurable_snd))
      have hmsg_prob : ∀ v : Fin K, IsProbabilityMeasure (uniformFinMeasure (L n v)) :=
        fun v ↦ isProbabilityMeasure_uniformFinMeasure (hL_ge1 n v)
      have hmap_msg : (wdmMsgMeasure (L n)).map (Function.eval k) = uniformFinMeasure (L n k) :=
        wdmMsgMeasure_def (L n) ▸
          (measurePreserving_eval (μ := fun v ↦ uniformFinMeasure (L n v)) k).map_eq
      have hmap_noise : (wdmNoiseMeasure n σ).map
          (fun η : Fin K → Fin n → ℂ ↦ fun t : Fin n' ↦ η k (idx t)) =
          Measure.pi fun _ : Fin n' ↦ complexGaussian1D 0 (2 * (σ k) ^ 2) := by
        have hslice_meas : Measurable (fun ηk : Fin n → ℂ ↦ fun t : Fin n' ↦ ηk (idx t)) :=
          measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (idx t)
        have hcomp : (fun η : Fin K → Fin n → ℂ ↦ fun t : Fin n' ↦ η k (idx t)) =
            (fun ηk : Fin n → ℂ ↦ fun t : Fin n' ↦ ηk (idx t)) ∘ Function.eval k := rfl
        rw [wdmNoiseMeasure_def, hcomp, ← Measure.map_map hslice_meas (measurable_pi_apply k),
          (measurePreserving_eval
            (μ := fun v : Fin K ↦ Measure.pi fun _ : Fin n ↦
              complexGaussian1D 0 (2 * (σ v) ^ 2))
            k).map_eq]
        exact map_interiorSlice_pi (by omega) (complexGaussian1D 0 (2 * (σ k) ^ 2))
      set ν_n' := Measure.pi fun _ : Fin n' ↦ complexGaussian1D 0 (2 * (σ k) ^ 2)
      have hmap_proj : (wdmCodeSampleMeasure (n := n) (L n) σ).map proj =
          (uniformFinMeasure (L n k)).prod ν_n' := by
        have hslice_meas : Measurable (fun η : Fin K → Fin n → ℂ ↦ fun t : Fin n' ↦ η k (idx t)) :=
          measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply (idx t)).comp (measurable_pi_apply k)
        rw [wdmCodeSampleMeasure_def, show proj = Prod.map (Function.eval k)
            (fun η : Fin K → Fin n → ℂ ↦ fun t : Fin n' ↦ η k (idx t)) from rfl,
          ← Measure.map_prod_map (wdmMsgMeasure (L n)) (wdmNoiseMeasure n σ)
            (measurable_pi_apply k) hslice_meas,
          hmap_msg, hmap_noise]
      let E_err : Set (Fin (L n k) × (Fin n' → ℂ)) :=
        {p | dec_k (fun t : Fin n' ↦ g_k * enc_k p.1 t + p.2 t) ≠ p.1}
      have hE_meas : MeasurableSet E_err := by
        have hadd_m : Measurable (fun p : Fin (L n k) × (Fin n' → ℂ) ↦
            fun t : Fin n' ↦ g_k * enc_k p.1 t + p.2 t) :=
          measurable_pi_iff.mpr fun t ↦
            ((measurable_of_countable (fun m : Fin (L n k) ↦ g_k * enc_k m t)).comp
              measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
        exact measurableSet_diagonal.compl.preimage ((hmeas_k.comp hadd_m).prodMk measurable_fst)
      have hset_pre : {ω | code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k} =
          proj ⁻¹' E_err := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hout_eq ω]; rfl
      obtain ⟨hint_f, hprod_err⟩ :=
        integral_measureReal_preimage_prod (uniformFinMeasure (L n k)) ν_n' hE_meas
      have herr_eq : (wdmCodeSampleMeasure (n := n) (L n) σ).real
          {ω | code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k} =
          (L n k : ℝ)⁻¹ * ∑ m : Fin (L n k),
            ν_n'.real {w : Fin n' → ℂ | dec_k (fun t ↦ g_k * enc_k m t + w t) ≠ m} := by
        rw [hset_pre, measureReal_def, ← Measure.map_apply hproj_meas hE_meas, hmap_proj,
          ← measureReal_def, ← hprod_err, integral_fintype hint_f]
        have hsing : ∀ m : Fin (L n k), (uniformFinMeasure (L n k)).real {m} = (L n k : ℝ)⁻¹ :=
          fun m ↦ by
            rw [measureReal_def, uniformFinMeasure_singleton (hL_ge1 n k) m, ENNReal.toReal_inv,
              ENNReal.toReal_natCast]
        simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]; rfl
      rw [herr_eq]
      have hexp_bound : (L n k : ℝ) * (2 : ℝ) ^ (-(n' : ℝ) * (I_awgn - δ)) ≤
          2 * (2 : ℝ) ^ (2 * (M : ℝ) * (r + δ)) * ((2 : ℝ) ^ (-δ)) ^ n := by
        refine (mul_le_mul_of_nonneg_right (hLk_upper n) (Real.rpow_nonneg zero_le_two _)).trans_eq
          ?_
        have hn'_cast : (n' : ℝ) = (n : ℝ) - 2 * (M : ℝ) := by
          dsimp only [n']; rw [Nat.cast_sub hnM.le, Nat.cast_mul, Nat.cast_ofNat]
        rw [hI_sub_δ, hn'_cast, mul_assoc, ← Real.rpow_add two_pos,
          show (n : ℝ) * r + -((n : ℝ) - 2 * (M : ℝ)) * (r + δ) =
            2 * (M : ℝ) * (r + δ) + (-δ) * (n : ℝ) by ring,
          Real.rpow_add two_pos, Real.rpow_mul zero_le_two (-δ) (n : ℝ),
          Real.rpow_natCast ((2 : ℝ) ^ (-δ)) n, ← mul_assoc]
      linarith [herr_k]
    · exact ⟨{ encoder := fun _ _ _ ↦ 0, peak_le := fun v _ _ ↦ by simpa using hP v,
               decoder := fun v _ ↦ ⟨0, hL_ge1 n v⟩,
               measurable_decoder := fun _ ↦ measurable_const }, fun h ↦ absurd h hnM⟩
  choose code hcode using fun n : ℕ ↦
    if hn1 : 1 ≤ n then hex_wdm n hn1
    else ⟨{ encoder := fun _ _ _ ↦ 0, peak_le := fun v _ _ ↦ by simpa using hP v,
            decoder := fun v _ ↦ ⟨0, hL_ge1 n v⟩,
            measurable_decoder := fun _ ↦ measurable_const }, fun h ↦ by omega⟩
  rw [isAchievableWDMRateTuple_def]
  refine ⟨fun v ↦ by by_cases hv : v = k <;> simp [hv, hr0],
    L, fun n _ ↦ code n, hrate_ev, ?_⟩
  have ht1 : Filter.Tendsto
      (fun n : ℕ ↦ V_awgn / (((n - 2 * M : ℕ) : ℝ) * δ ^ 2)) Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun m : ℕ ↦ (V_awgn / δ ^ 2) * (1 / (m : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := V_awgn / δ ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
    have hshift : Filter.Tendsto (fun n : ℕ ↦ n - 2 * M) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2 * M, fun n hn ↦ by omega⟩
    refine (hbase.comp hshift).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
  have hpow_lt1 : (2 : ℝ) ^ (-δ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hδ)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (2 : ℝ) ^ (2 * (M : ℝ) * (r + δ)) * ((2 : ℝ) ^ (-δ)) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 2 * (2 : ℝ) ^ (2 * (M : ℝ) * (r + δ)))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two (-δ)) hpow_lt1)
  refine squeeze_zero' ?_ ?_ (by simpa using ht1.add ht2)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [dite_eq_left_of_eq_true (eq_true hn1)]; exact jointAvgError_nonneg σ M c (code n)
  · filter_upwards [eventually_gt_atTop (2 * M)] with n hnM
    have hn1 : 1 ≤ n := by omega
    rw [dite_eq_left_of_eq_true (eq_true hn1)]
    exact hcode n hnM

/-- **Analytical lower-bound point in `capacityRegion`**: for nonnegative peak power budgets
`0 ≤ P w`, positive noise standard deviation `0 < σ k`, memory length `M`, and *any* real XPM
coupling array `c : Fin K → Fin K → ℤ → ℝ`, the single-user rate tuple
`Pi.single k (wdmCapacityLowerBound P σ M c k)` belongs to `capacityRegion P σ M c`. -/
theorem pi_single_wdmCapacityLowerBound_mem_capacityRegion {K : ℕ}
    {P σ : Fin K → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    Pi.single k (wdmCapacityLowerBound P σ M c k) ∈ capacityRegion P σ M c := by
  set B := wdmCapacityLowerBound P σ M c k
  have hB_nn : 0 ≤ B := wdmCapacityLowerBound_nonneg σ M c (hP k)
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [← hB0, Pi.single_zero]; exact zero_mem_capacityRegion hP σ M c
  · let rseq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 1)) * B
    have hcont_single : Continuous (fun x : ℝ ↦ Pi.single (M := fun _ : Fin K ↦ ℝ) k x) :=
      continuous_pi fun v ↦ by
        by_cases hv : v = k
        · subst hv; simpa only [Pi.single_eq_same] using continuous_id'
        · simpa only [Pi.single_eq_of_ne hv] using continuous_const
    have hr_lim : Filter.Tendsto rseq Filter.atTop (nhds B) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 1)) * B)
          Filter.atTop (nhds ((1 - 0) * B)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat).mul
          tendsto_const_nhds
      simpa [rseq] using h1
    refine (isClosed_capacityRegion P σ M c).mem_of_tendsto
      ((hcont_single.tendsto B).comp hr_lim) (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp_apply, rseq]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfrac_le1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm_pos.le
    have hfrac_pos : 0 < 1 / ((m : ℝ) + 1) := div_pos zero_lt_one hm_pos
    have hr0 : 0 ≤ (1 - 1 / ((m : ℝ) + 1)) * B := mul_nonneg (sub_nonneg.mpr hfrac_le1) hB_pos.le
    have hr_lt : (1 - 1 / ((m : ℝ) + 1)) * B < B := by nlinarith [mul_pos hfrac_pos hB_pos]
    exact subset_capacityRegion P σ M c
      (isAchievableWDMRateTuple_single_of_lt_lowerBound hP hσk M c hr0 hr_lt)

end WDMChannelEmbedding

end Papers.arxiv_2205_12193
end
