module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yarcev, "Limit case of
   Hardy-Littlewood-Sobolev inequality for martingales", arXiv:2212.12080,
   https://arxiv.org/abs/2212.12080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12080.RieszPotential

import PaperLib.Probability.Martingale.ConvexComposition

/-!
# Martingale `H₁`–`BMO` Duality via Doob's `L^2` Maximal Inequality

Formalizes the `H₁`–`BMO` duality bound (`main.tex:86, 259`) of Dmitry Yarcev,
*Limit case of Hardy--Littlewood--Sobolev inequality for martingales* (`arXiv:2212.12080`):
if `U ∈ L^1(P)` satisfies `|𝔼[U g]| ≤ K ‖g‖_{H₁}` for every bounded strongly measurable function `g`
with respect to an atomic filtration `{ℱ_n}`, then `‖U‖_{BMO} ≤ 2 K`.

## Main declarations

* `Papers.arxiv_2212_12080.bmoSeminorm_le_of_h1_pairing`: `H₁`–`BMO` duality estimate
  `‖U‖_{BMO} ≤ 2 K` via atom-localized truncations and Doob's `L^2` maximal inequality.

## Source correspondence

* Section 2 (`main.tex:86`) and Section 8 (`main.tex:259`): `bmoSeminorm_le_of_h1_pairing`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2212_12080

section H1BMODuality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma lintegral_sq_martingaleMaxENN_le_four_mul {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ∫⁻ ω, martingaleMaxENN P ℱ g ω ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal 4 * ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂P := by
  set X : ℕ → Ω → ℝ := fun k ω ↦ condExpOp P ℱ k g ω
  have hX_mart : Martingale X ℱ P := martingale_condExp g ℱ P
  have hX_mem : ∀ N : ℕ, MemLp (X N) 2 P := fun N ↦ hg.condExp (by norm_num)
  have h2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hm : ∀ N : ℕ, Measurable (fun ω ↦ ‖martingaleMaxPartial P ℱ g N ω‖ₑ ^ (2 : ℝ)) :=
    fun N ↦ ((measurable_martingaleMaxPartial P ℱ g N).mono (ℱ.le N) le_rfl).eNorm.pow_const 2
  have hmono : Monotone (fun N ω ↦ ‖martingaleMaxPartial P ℱ g N ω‖ₑ ^ (2 : ℝ)) :=
    fun N₁ N₂ hN ω ↦ by
      have hle := martingaleMaxPartial_mono P ℱ g hN ω
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (martingaleMaxPartial_nonneg P ℱ g N₁ ω),
        abs_of_nonneg (martingaleMaxPartial_nonneg P ℱ g N₂ ω)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)
  have hsup_eq : (fun ω ↦ martingaleMaxENN P ℱ g ω ^ (2 : ℝ)) =
      fun ω ↦ ⨆ N : ℕ, ‖martingaleMaxPartial P ℱ g N ω‖ₑ ^ (2 : ℝ) := by
    ext ω
    rw [martingaleMaxENN_eq_iSup_partial]
    set u : ℕ → ℝ≥0∞ := fun N ↦ ‖martingaleMaxPartial P ℱ g N ω‖ₑ
    have hu_mono : Monotone u := fun N₁ N₂ hN ↦ by
      dsimp only [u]
      rw [Real.eNorm_eq_ofReal (martingaleMaxPartial_nonneg P ℱ g N₁ ω),
        Real.eNorm_eq_ofReal (martingaleMaxPartial_nonneg P ℱ g N₂ ω)]
      exact ENNReal.ofReal_le_ofReal (martingaleMaxPartial_mono P ℱ g hN ω)
    rw [ENNReal.rpow_two]
    simp_rw [ENNReal.rpow_two]
    refine le_antisymm ?_ (iSup_le fun N ↦ pow_le_pow_left' (le_iSup u N) 2)
    rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun N ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun M ↦ ?_
    calc
      u N * u M ≤ u (max N M) * u (max N M) :=
        mul_le_mul' (hu_mono (le_max_left N M)) (hu_mono (le_max_right N M))
      _ = u (max N M) ^ 2 := (sq _).symm
      _ ≤ ⨆ K : ℕ, u K ^ 2 := le_iSup (fun K ↦ u K ^ 2) (max N M)
  rw [hsup_eq, lintegral_iSup hm hmono]
  refine iSup_le fun N ↦ ?_
  have hdoob := hX_mart.integral_rpow_partialSups_norm_le (p := 2) one_lt_two (h2_eq ▸ hX_mem N)
  have h4 : ((2 : ℝ) / ((2 : ℝ) - 1)) ^ (2 : ℝ) = 4 := by norm_num
  rw [h4] at hdoob
  have hmax_mem : MemLp (martingaleMaxPartial P ℱ g N) (ENNReal.ofReal 2) P := by
    have h := hX_mart.memLp_partialSups_norm (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hX_mem N)
    have hdef : martingaleMaxPartial P ℱ g N =
        partialSups (fun k ω ↦ |condExpOp P ℱ k g ω|) N :=
      funext fun ω ↦ martingaleMaxPartial_def P ℱ g N ω
    rw [hdef]
    simpa [X, Real.norm_eq_abs, h2_eq] using h
  have hmax_int : Integrable (fun ω ↦ martingaleMaxPartial P ℱ g N ω ^ (2 : ℝ)) P :=
    (hmax_mem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (martingaleMaxPartial_nonneg P ℱ g N ω)])
  have hXN_int : Integrable (fun ω ↦ ‖X N ω‖ ^ (2 : ℝ)) P :=
    ((h2_eq ▸ hX_mem N).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun ω ↦ by
        simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)])
  have hlhs_eq : ∫⁻ ω, ‖martingaleMaxPartial P ℱ g N ω‖ₑ ^ (2 : ℝ) ∂P =
      ENNReal.ofReal (∫ ω, martingaleMaxPartial P ℱ g N ω ^ (2 : ℝ) ∂P) := by
    have hcongr : ∫⁻ ω, ENNReal.ofReal (martingaleMaxPartial P ℱ g N ω ^ (2 : ℝ)) ∂P =
        ∫⁻ ω, ‖martingaleMaxPartial P ℱ g N ω ^ (2 : ℝ)‖ₑ ∂P :=
      lintegral_congr fun ω ↦
        (Real.eNorm_eq_ofReal (Real.rpow_nonneg (martingaleMaxPartial_nonneg P ℱ g N ω) _)).symm
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (martingaleMaxPartial_nonneg P ℱ g N ω) _)
      hmax_int.aestronglyMeasurable,
      hcongr, ENNReal.ofReal_toReal (hmax_int.2.ne)]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only
    rw [Real.eNorm_eq_ofReal (martingaleMaxPartial_nonneg P ℱ g N ω),
      ENNReal.ofReal_rpow_of_nonneg (martingaleMaxPartial_nonneg P ℱ g N ω) (by norm_num),
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (martingaleMaxPartial_nonneg P ℱ g N ω) _)]
  have hrhs_eq : ENNReal.ofReal (∫ ω, ‖X N ω‖ ^ (2 : ℝ) ∂P) = ∫⁻ ω, ‖X N ω‖ₑ ^ (2 : ℝ) ∂P := by
    have hcongr : ∫⁻ ω, ENNReal.ofReal (‖X N ω‖ ^ (2 : ℝ)) ∂P =
        ∫⁻ ω, ‖‖X N ω‖ ^ (2 : ℝ)‖ₑ ∂P :=
      lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)).symm
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hXN_int.aestronglyMeasurable,
      hcongr, ENNReal.ofReal_toReal (hXN_int.2.ne)]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only
    rw [Real.eNorm_eq_ofReal (r := ‖X N ω‖ ^ (2 : ℝ)) (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  have hce_sq : ∫⁻ ω, ‖X N ω‖ₑ ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂P := by
    have hce : eLpNorm (X N) 2 P ≤ eLpNorm g 2 P :=
      eLpNorm_condExp_le_eLpNorm (p := 2) (m := ℱ N) g (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hpow := ENNReal.rpow_le_rpow hce (by norm_num : (0 : ℝ) ≤ 2)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hX_mem N).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg.aestronglyMeasurable] at hpow
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    simp only [ENNReal.toReal_ofNat, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at hpow
    exact hpow
  calc
    ∫⁻ ω, ‖martingaleMaxPartial P ℱ g N ω‖ₑ ^ (2 : ℝ) ∂P
      = ENNReal.ofReal (∫ ω, martingaleMaxPartial P ℱ g N ω ^ (2 : ℝ) ∂P) := hlhs_eq
    _ ≤ ENNReal.ofReal (4 * ∫ ω, ‖X N ω‖ ^ (2 : ℝ) ∂P) := ENNReal.ofReal_le_ofReal hdoob
    _ = ENNReal.ofReal 4 * ENNReal.ofReal (∫ ω, ‖X N ω‖ ^ (2 : ℝ) ∂P) :=
        ENNReal.ofReal_mul (by norm_num)
    _ = ENNReal.ofReal 4 * ∫⁻ ω, ‖X N ω‖ₑ ^ (2 : ℝ) ∂P := by rw [hrhs_eq]
    _ ≤ ENNReal.ofReal 4 * ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂P :=
        mul_le_mul_of_nonneg_left hce_sq zero_le

private lemma setIntegral_sub_mean_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Set Ω} (_ha : MeasurableSet[mΩ] a) (hpos : 0 < P.real a) {h : Ω → ℝ}
    {M : ℝ} (hh_meas : StronglyMeasurable[mΩ] h) (hh_bdd : ∀ ω, |h ω| ≤ M) :
    let c := (P.real a)⁻¹ * ∫ ω in a, h ω ∂P
    ∫ ω in a, (h ω - c) ^ 2 ∂P ≤ ∫ ω in a, h ω ^ 2 ∂P := by
  intro c
  have hh_mem : MemLp h ∞ P := MemLp.of_bound hh_meas.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bdd ω)
  have hh_int : Integrable h P := memLp_one_iff_integrable.mp (hh_mem.mono_exponent le_top)
  have hh2_int : Integrable (fun ω ↦ h ω ^ 2) P := (hh_mem.mono_exponent le_top).integrable_sq
  have hhc_int : Integrable (fun ω ↦ 2 * c * h ω) P := hh_int.const_mul (2 * c)
  have hc2_int : Integrable (fun _ : Ω ↦ c ^ 2) P := integrable_const (c ^ 2)
  have hsub_int : Integrable (fun ω ↦ 2 * c * h ω - c ^ 2) P :=
    (hhc_int.sub hc2_int).congr (Eventually.of_forall fun _ ↦ rfl)
  have hexp : ∫ ω in a, (h ω - c) ^ 2 ∂P =
      ∫ ω in a, h ω ^ 2 ∂P - (2 * c * ∫ ω in a, h ω ∂P - P.real a * c ^ 2) := by
    have h1 : (fun ω ↦ (h ω - c) ^ 2) = fun ω ↦ h ω ^ 2 - (2 * c * h ω - c ^ 2) := by
      ext ω; ring
    rw [h1,
      integral_sub (f := fun ω ↦ h ω ^ 2) (g := fun ω ↦ 2 * c * h ω - c ^ 2)
        hh2_int.integrableOn hsub_int.integrableOn,
      integral_sub (f := fun ω ↦ 2 * c * h ω) (g := fun _ ↦ c ^ 2)
        hhc_int.integrableOn hc2_int.integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul]
  have hident : 2 * c * ∫ ω in a, h ω ∂P - P.real a * c ^ 2 = P.real a * c ^ 2 := by
    dsimp only [c]
    have hmul : P.real a * ((P.real a)⁻¹ * ∫ ω in a, h ω ∂P) = ∫ ω in a, h ω ∂P := by
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have hsq : P.real a * ((P.real a)⁻¹ * ∫ ω in a, h ω ∂P) ^ 2 =
        ((P.real a)⁻¹ * ∫ ω in a, h ω ∂P) * ∫ ω in a, h ω ∂P := by
      rw [sq, ← mul_assoc, hmul]; ring
    linarith
  rw [hexp, hident]
  linarith [mul_nonneg hpos.le (sq_nonneg c)]

private lemma bmoAtomOscSq_le_of_h1_pairing {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) {U : Ω → ℝ} (hU : Integrable U P)
    {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ g : Ω → ℝ, StronglyMeasurable[mΩ] g → (∃ M : ℝ, ∀ ω, |g ω| ≤ M) →
      |∫ ω, U ω * g ω ∂P| ≤ K * (h1Norm P ℱ g).toReal)
    (n : ℕ) (ω₀ : Ω) :
    bmoAtomOscSq P ℱ U n ω₀ ≤ ENNReal.ofReal (2 * K) ^ (2 : ℝ) := by
  set a : Set Ω := atomOf (ℱ n) ω₀
  have ha_fn : MeasurableSet[ℱ n] a := measurableSet_atomOf (hℱ.atomic n) ω₀
  have ha : MeasurableSet[mΩ] a := (ℱ.le n) a ha_fn
  by_cases hPa : P a = 0
  · rw [bmoAtomOscSq_def]
    have h0 : P.restrict (atomOf (ℱ n) ω₀) = 0 := Measure.restrict_eq_zero.mpr hPa
    simp [h0]
  · have hPa_pos : 0 < P a := pos_iff_ne_zero.mpr hPa
    have hpa_pos : 0 < P.real a := ENNReal.toReal_pos hPa (measure_ne_top P a)
    set U' : Ω → ℝ := hU.1.mk U
    have hU'_meas : StronglyMeasurable[mΩ] U' := hU.1.stronglyMeasurable_mk
    have hU_ae : U =ᵐ[P] U' := hU.1.ae_eq_mk
    set d : Ω → ℝ := fun ω ↦ U' ω - condExpOp P ℱ n U ω
    have hd_meas : StronglyMeasurable[mΩ] d :=
      hU'_meas.sub ((stronglyMeasurable_condExpOp n U).mono (ℱ.le n))
    have hd_int : Integrable d P := (hU.congr hU_ae).sub (integrable_condExpOp n U)
    have hd_ae : (fun ω ↦ U ω - condExpOp P ℱ n U ω) =ᵐ[P] d := by
      filter_upwards [hU_ae] with ω hω
      simp [d, hω]
    have hd_setInt : ∫ ω in a, d ω ∂P = 0 := by
      have h1 : ∫ ω in a, d ω ∂P = ∫ ω in a, (U ω - condExpOp P ℱ n U ω) ∂P :=
        setIntegral_congr_ae ha (hd_ae.symm.mono fun ω hω _ ↦ hω)
      rw [h1, integral_sub hU.integrableOn (integrable_condExpOp n U).integrableOn,
        condExpOp_def, setIntegral_condExp (ℱ.le n) hU ha_fn, sub_self]
    let trunc (M : ℕ) (ω : Ω) : ℝ := max (-(M : ℝ)) (min (M : ℝ) (d ω))
    have htrunc_meas : ∀ M : ℕ, StronglyMeasurable[mΩ] (trunc M) := fun M ↦
      stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hd_meas)
    have htrunc_bdd : ∀ (M : ℕ) (ω : Ω), |trunc M ω| ≤ (M : ℝ) := fun M ω ↦
      abs_le.mpr ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
    have hM_bound : ∀ M : ℕ, ∫ ω in a, trunc M ω ^ 2 ∂P ≤ (2 * K) ^ 2 * P.real a := by
      intro M
      let cbar : ℝ := (P.real a)⁻¹ * ∫ ω in a, trunc M ω ∂P
      let gM : Ω → ℝ := a.indicator (fun ω ↦ trunc M ω - cbar)
      have hgM_meas : StronglyMeasurable[mΩ] gM :=
        (htrunc_meas M |>.sub stronglyMeasurable_const).indicator ha
      have ht_norm_int : Integrable (fun ω ↦ |trunc M ω|) P :=
        Integrable.of_bound (htrunc_meas M).norm.aestronglyMeasurable (M : ℝ)
          (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_bdd M ω)
      have hcbar_bdd : |cbar| ≤ (M : ℝ) := by
        dsimp only [cbar]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpa_pos.le), ← Real.norm_eq_abs]
        calc
          (P.real a)⁻¹ * ‖∫ ω in a, trunc M ω ∂P‖
            ≤ (P.real a)⁻¹ * ∫ ω in a, ‖trunc M ω‖ ∂P :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                (inv_nonneg.mpr hpa_pos.le)
          _ ≤ (P.real a)⁻¹ * ∫ _ in a, (M : ℝ) ∂P :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_on ht_norm_int.integrableOn
                  integrableOn_const ha fun ω _ ↦ by
                    simpa [Real.norm_eq_abs] using htrunc_bdd M ω)
                (inv_nonneg.mpr hpa_pos.le)
          _ = (M : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpa_pos.ne', one_mul]
      have hgM_bdd : ∀ ω : Ω, |gM ω| ≤ 2 * (M : ℝ) := fun ω ↦ by
        dsimp only [gM]
        by_cases hω : ω ∈ a
        · rw [Set.indicator_of_mem hω]
          calc |trunc M ω - cbar| ≤ |trunc M ω| + |cbar| := abs_sub _ _
            _ ≤ (M : ℝ) + (M : ℝ) := add_le_add (htrunc_bdd M ω) hcbar_bdd
            _ = 2 * (M : ℝ) := by ring
        · rw [Set.indicator_of_notMem hω, abs_zero]
          positivity
      have hgM_top : MemLp gM ⊤ P :=
        MemLp.of_bound hgM_meas.aestronglyMeasurable (2 * (M : ℝ))
          (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hgM_bdd ω)
      have hgM_mem2 : MemLp gM 2 P := hgM_top.mono_exponent le_top
      have hgM_int : Integrable gM P :=
        memLp_one_iff_integrable.mp (hgM_top.mono_exponent le_top)
      have hgM_setInt_a : ∫ ω in a, gM ω ∂P = 0 := by
        have hcongr : Set.EqOn gM (fun ω ↦ trunc M ω - cbar) a :=
          fun ω hω ↦ Set.indicator_of_mem hω _
        have ht_int : Integrable (trunc M) P :=
          memLp_one_iff_integrable.mp ((MemLp.of_bound (htrunc_meas M).aestronglyMeasurable (M : ℝ)
            (Eventually.of_forall fun ω ↦ by
              simpa [Real.norm_eq_abs] using htrunc_bdd M ω)).mono_exponent le_top)
        rw [setIntegral_congr_fun ha hcongr,
          integral_sub ht_int.integrableOn integrableOn_const,
          setIntegral_const, smul_eq_mul]
        dsimp only [cbar]
        rw [← mul_assoc, mul_inv_cancel₀ hpa_pos.ne', one_mul, sub_self]
      have hgM_support : ∀ k : ℕ, ∀ᵐ ω ∂P, ω ∉ a → condExpOp P ℱ k gM ω = 0 := by
        intro k
        rcases le_or_gt k n with hkn | hnk
        · have hce0 : condExpOp P ℱ k gM =ᵐ[P] 0 := by
            rw [condExpOp_def]
            refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hgM_int
              (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
              aestronglyMeasurable_zero).symm
            rw [integral_zero]
            have hsn : MeasurableSet[ℱ n] s := ℱ.mono hkn s hs
            by_cases hω₀ : ω₀ ∈ s
            · have hasub : a ⊆ s := atomOf_subset_of_measurableSet hsn hω₀
              have hrest : ∫ ω in s \ a, gM ω ∂P = 0 := by
                refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
                simp [gM, hω.2]
              rw [← Set.sdiff_union_of_subset hasub,
                setIntegral_union disjoint_sdiff_self_left ha
                  hgM_int.integrableOn hgM_int.integrableOn,
                hrest, hgM_setInt_a, add_zero]
            · have hasub : a ⊆ sᶜ := atomOf_subset_of_measurableSet hsn.compl hω₀
              refine (setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_).symm
              have hnot_a : ω ∉ a := fun hωa ↦ hasub hωa hω
              simp [gM, hnot_a]
          filter_upwards [hce0] with ω hω _
          exact hω
        · have hac_fn : MeasurableSet[ℱ k] aᶜ := (ℱ.mono hnk.le a ha_fn).compl
          have hind_eq : aᶜ.indicator gM = 0 := by
            ext ω
            by_cases hω : ω ∈ a <;> simp [gM, hω]
          have hce_ind := condExp_indicator hgM_int hac_fn
          rw [hind_eq, condExp_zero] at hce_ind
          filter_upwards [hce_ind] with ω hω hnot_a
          have hmem : ω ∈ aᶜ := hnot_a
          simpa [condExpOp_def, hmem] using hω.symm
      have hmax_supp : ∀ᵐ ω ∂P, ω ∉ a → martingaleMaxENN P ℱ gM ω = 0 := by
        filter_upwards [ae_all_iff.mpr hgM_support] with ω hω hnot_a
        rw [martingaleMaxENN_def]
        refine ENNReal.iSup_eq_zero.mpr fun k ↦ ?_
        simp [hω k hnot_a]
      have hh1_eq : h1Norm P ℱ gM = ∫⁻ ω, a.indicator (1 : Ω → ℝ≥0∞) ω *
          martingaleMaxENN P ℱ gM ω ∂P := by
        rw [h1Norm_def]
        refine lintegral_congr_ae ?_
        filter_upwards [hmax_supp] with ω hω
        by_cases hmem : ω ∈ a
        · simp [hmem]
        · simp [hmem, hω hmem]
      have hcs : h1Norm P ℱ gM ≤ P a ^ (1 / 2 : ℝ) *
          (∫⁻ ω, martingaleMaxENN P ℱ gM ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
        rw [hh1_eq]
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P
          (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2))
          (Measurable.indicator (measurable_const (a := (1 : ℝ≥0∞))) ha).aemeasurable
          (measurable_martingaleMaxENN P ℱ gM).aemeasurable
        have h1 : ∫⁻ ω, a.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω ^ (2 : ℝ) ∂P = P a := by
          have hind2 : ∀ ω, a.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω ^ (2 : ℝ) = a.indicator 1 ω :=
            fun ω ↦ by by_cases hω : ω ∈ a <;> simp [hω]
          rw [lintegral_congr hind2, lintegral_indicator_one ha]
        have h22 : (2 : ℝ).conjExponent = 2 := by
          unfold Real.conjExponent; norm_num
        dsimp only [Pi.mul_apply] at hholder
        rw [h1, h22] at hholder
        exact hholder
      have hgM_sq_lint :
          ∫⁻ ω, ‖gM ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (∫ ω in a, trunc M ω ^ 2 ∂P) := by
        have hgM2_int : Integrable (fun ω ↦ gM ω ^ 2) P := hgM_mem2.integrable_sq
        have hl1 : ∫⁻ ω, ‖gM ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, gM ω ^ 2 ∂P) := by
          have hcongr : ∫⁻ ω, ENNReal.ofReal (gM ω ^ 2) ∂P = ∫⁻ ω, ‖gM ω ^ 2‖ₑ ∂P :=
            lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
              hgM2_int.aestronglyMeasurable, hcongr, ENNReal.ofReal_toReal hgM2_int.2.ne]
          refine lintegral_congr fun ω ↦ ?_
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
            Real.rpow_two, sq_abs, Real.eNorm_eq_ofReal (sq_nonneg _)]
        have hl2 : ∫ ω, gM ω ^ 2 ∂P = ∫ ω in a, (trunc M ω - cbar) ^ 2 ∂P := by
          rw [← setIntegral_univ, ← Set.union_compl_self a,
            setIntegral_union (f := fun ω ↦ gM ω ^ 2) disjoint_compl_right ha.compl
              hgM2_int.integrableOn hgM2_int.integrableOn]
          have hcompl : ∫ ω in aᶜ, gM ω ^ 2 ∂P = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
            have hnot : ω ∉ a := hω
            simp [gM, hnot]
          have hcongr : Set.EqOn (fun ω ↦ gM ω ^ 2) (fun ω ↦ (trunc M ω - cbar) ^ 2) a :=
            fun ω hω ↦ by simp [gM, hω]
          rw [hcompl, add_zero, setIntegral_congr_fun ha hcongr]
        rw [hl1, hl2]
        exact ENNReal.ofReal_le_ofReal
          (setIntegral_sub_mean_sq_le ha hpa_pos (htrunc_meas M) (htrunc_bdd M))
      have hmax_sq := (lintegral_sq_martingaleMaxENN_le_four_mul ℱ hgM_mem2).trans
        (mul_le_mul_of_nonneg_left hgM_sq_lint zero_le)
      have hh1_enn : h1Norm P ℱ gM ≤ ENNReal.ofReal (2 * Real.sqrt (P.real a) *
          Real.sqrt (∫ ω in a, trunc M ω ^ 2 ∂P)) := by
        have hpow := ENNReal.rpow_le_rpow hmax_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (x := 4) (by norm_num) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (x := ∫ ω in a, trunc M ω ^ 2 ∂P)
            (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)] at hpow
        have hPa_eq : P a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (P.real a)) := by
          rw [Measure.real_def, Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (P a).toReal)
              (by norm_num),
            ENNReal.ofReal_toReal (measure_ne_top P a)]
        have h4_eq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by norm_num
        rw [h4_eq, ← Real.sqrt_eq_rpow] at hpow
        calc
          h1Norm P ℱ gM
            ≤ P a ^ (1 / 2 : ℝ) *
                (∫⁻ ω, martingaleMaxENN P ℱ gM ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hcs
          _ ≤ ENNReal.ofReal (Real.sqrt (P.real a)) *
                (ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt (∫ ω in a, trunc M ω ^ 2 ∂P))) := by
              rw [hPa_eq]
              exact mul_le_mul_of_nonneg_left hpow zero_le
          _ = ENNReal.ofReal (2 * Real.sqrt (P.real a) *
                Real.sqrt (∫ ω in a, trunc M ω ^ 2 ∂P)) := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
              congr 1; ring
      have hh1_real : (h1Norm P ℱ gM).toReal ≤
          2 * Real.sqrt (P.real a) * Real.sqrt (∫ ω in a, trunc M ω ^ 2 ∂P) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh1_enn
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      have hpair_ge : ∫ ω in a, trunc M ω ^ 2 ∂P ≤ ∫ ω, U ω * gM ω ∂P := by
        have hU'g_int : Integrable (fun ω ↦ U' ω * gM ω) P :=
          (memLp_one_iff_integrable.mpr (hU.congr hU_ae)).integrable_mul hgM_top
        have hUg_eq : ∫ ω, U ω * gM ω ∂P = ∫ ω in a, d ω * gM ω ∂P := by
          have h1 : ∫ ω, U ω * gM ω ∂P = ∫ ω in a, U' ω * gM ω ∂P := by
            rw [integral_congr_ae (hU_ae.mono fun ω hω ↦ by rw [hω]),
              ← setIntegral_univ, ← Set.union_compl_self a,
              setIntegral_union (f := fun ω ↦ U' ω * gM ω) disjoint_compl_right ha.compl
                hU'g_int.integrableOn hU'g_int.integrableOn]
            have hc : ∫ ω in aᶜ, U' ω * gM ω ∂P = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
              have hnot : ω ∉ a := hω
              simp [gM, hnot]
            rw [hc, add_zero]
          have hconst_E : ∀ ω ∈ a, condExpOp P ℱ n U ω = condExpOp P ℱ n U ω₀ := fun ω hω ↦
            stronglyMeasurable_eq_const_on_atom (stronglyMeasurable_condExpOp n U) hω
          have hEg : ∫ ω in a, condExpOp P ℱ n U ω * gM ω ∂P = 0 := by
            have hcongr : Set.EqOn (fun ω ↦ condExpOp P ℱ n U ω * gM ω)
                (fun ω ↦ condExpOp P ℱ n U ω₀ * gM ω) a := fun ω hω ↦ by
              simp [hconst_E ω hω]
            rw [setIntegral_congr_fun ha hcongr, integral_const_mul, hgM_setInt_a, mul_zero]
          rw [h1]
          have hsub_fn : (fun ω ↦ d ω * gM ω) =
              fun ω ↦ U' ω * gM ω - condExpOp P ℱ n U ω * gM ω := by
            ext ω; dsimp [d]; ring
          have hEg_int : Integrable (fun ω ↦ condExpOp P ℱ n U ω * gM ω) P :=
            (memLp_one_iff_integrable.mpr (integrable_condExpOp n U)).integrable_mul hgM_top
          rw [hsub_fn, integral_sub hU'g_int.integrableOn hEg_int.integrableOn, hEg, sub_zero]
        have htrunc_top : MemLp (trunc M) ⊤ P :=
          MemLp.of_bound (htrunc_meas M).aestronglyMeasurable (M : ℝ)
            (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_bdd M ω)
        have hd_trunc_int : Integrable (fun ω ↦ d ω * trunc M ω) P :=
          (memLp_one_iff_integrable.mpr hd_int).integrable_mul htrunc_top
        have hdg_eq : ∫ ω in a, d ω * gM ω ∂P = ∫ ω in a, d ω * trunc M ω ∂P := by
          have hcongr :
              Set.EqOn (fun ω ↦ d ω * gM ω) (fun ω ↦ d ω * trunc M ω - cbar * d ω) a :=
            fun ω hω ↦ by simp [gM, hω]; ring
          rw [setIntegral_congr_fun ha hcongr,
            integral_sub hd_trunc_int.integrableOn (hd_int.const_mul cbar).integrableOn,
            integral_const_mul, hd_setInt, mul_zero, sub_zero]
        rw [hUg_eq, hdg_eq]
        have ht2_int : Integrable (fun ω ↦ trunc M ω ^ 2) P :=
          Integrable.of_bound ((htrunc_meas M).measurable.pow_const 2).aestronglyMeasurable
            ((M : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (htrunc_bdd M ω) 2)
        refine setIntegral_mono_on ht2_int.integrableOn hd_trunc_int.integrableOn ha fun ω _ ↦ ?_
        dsimp only [trunc]
        rcases le_or_gt (d ω) (-(M : ℝ)) with hle | hgt
        · rw [min_eq_right (hle.trans (by linarith [Nat.cast_nonneg (α := ℝ) M])),
            max_eq_left hle]
          nlinarith [Nat.cast_nonneg (α := ℝ) M]
        · rw [max_eq_right (le_min (by linarith [Nat.cast_nonneg (α := ℝ) M]) hgt.le)]
          rcases le_or_gt (d ω) (M : ℝ) with hle2 | hgt2
          · rw [min_eq_right hle2]; ring_nf; exact le_rfl
          · rw [min_eq_left hgt2.le]
            nlinarith [Nat.cast_nonneg (α := ℝ) M]
      set I : ℝ := ∫ ω in a, trunc M ω ^ 2 ∂P
      have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
      have hI_le : I ≤ (2 * K * Real.sqrt (P.real a)) * Real.sqrt I := by
        calc
          I ≤ ∫ ω, U ω * gM ω ∂P := hpair_ge
          _ ≤ |∫ ω, U ω * gM ω ∂P| := le_abs_self _
          _ ≤ K * (h1Norm P ℱ gM).toReal := hpair gM hgM_meas ⟨2 * (M : ℝ), hgM_bdd⟩
          _ ≤ K * (2 * Real.sqrt (P.real a) * Real.sqrt I) :=
              mul_le_mul_of_nonneg_left hh1_real hK
          _ = (2 * K * Real.sqrt (P.real a)) * Real.sqrt I := by ring
      rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
      · rw [← hI0]; positivity
      · have hsqrt_pos : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI_pos
        have hsqrt_le : Real.sqrt I ≤ 2 * K * Real.sqrt (P.real a) := by
          have h1 : Real.sqrt I * Real.sqrt I ≤ (2 * K * Real.sqrt (P.real a)) * Real.sqrt I := by
            rwa [Real.mul_self_sqrt hI_nn]
          exact le_of_mul_le_mul_right h1 hsqrt_pos
        calc
          I = Real.sqrt I ^ 2 := (Real.sq_sqrt hI_nn).symm
          _ ≤ (2 * K * Real.sqrt (P.real a)) ^ 2 :=
              pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
          _ = (2 * K) ^ 2 * P.real a := by
              rw [mul_pow, Real.sq_sqrt hpa_pos.le]
    have hm_enorm : ∀ M : ℕ, Measurable (fun ω ↦ ‖trunc M ω‖ₑ ^ (2 : ℝ)) := fun M ↦
      (htrunc_meas M).measurable.eNorm.pow_const 2
    have hmono_enorm : Monotone (fun M ω ↦ ‖trunc M ω‖ₑ ^ (2 : ℝ)) := fun M₁ M₂ hM ω ↦ by
      have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
      have habs : |trunc M₁ ω| ≤ |trunc M₂ ω| := by
        dsimp only [trunc]
        rcases le_total (d ω) 0 with hle0 | hge0
        · rw [min_eq_right (hle0.trans (Nat.cast_nonneg M₁)),
            min_eq_right (hle0.trans (Nat.cast_nonneg M₂)),
            abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg M₁)) hle0),
            abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg M₂)) hle0)]
          linarith [max_le_max_right (d ω) (neg_le_neg hM')]
        · rw [max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg M₁)).trans
              (le_min (Nat.cast_nonneg M₁) hge0)),
            max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg M₂)).trans
              (le_min (Nat.cast_nonneg M₂) hge0)),
            abs_of_nonneg (le_min (Nat.cast_nonneg M₁) hge0),
            abs_of_nonneg (le_min (Nat.cast_nonneg M₂) hge0)]
          exact min_le_min_right (d ω) hM'
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal habs) (by norm_num)
    have hsup_enorm : ∀ ω : Ω, (⨆ M : ℕ, ‖trunc M ω‖ₑ ^ (2 : ℝ)) = ‖d ω‖ₑ ^ (2 : ℝ) := fun ω ↦ by
      refine le_antisymm (iSup_le fun M ↦ ?_) ?_
      · have habs : |trunc M ω| ≤ |d ω| := by
          dsimp only [trunc]; have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; rw [abs_le]
          refine ⟨?_, max_le (by linarith [abs_nonneg (d ω)])
            ((min_le_right _ _).trans (le_abs_self _))⟩
          rcases le_total (d ω) (M : ℝ) with h | h
          · exact (neg_abs_le (d ω)).trans (le_max_of_le_right (le_min h le_rfl))
          · have habsd : |d ω| = d ω := abs_of_nonneg (hM0.trans h)
            exact le_max_of_le_left (by linarith)
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal habs) (by norm_num)
      · obtain ⟨M, hM⟩ := exists_nat_ge |d ω|
        refine le_iSup_of_le M ?_
        have heq : trunc M ω = d ω := by
          dsimp only [trunc]
          rw [min_eq_right ((le_abs_self (d ω)).trans hM),
            max_eq_right (by linarith [neg_abs_le (d ω)])]
        rw [heq]
    have hset_lint : ∫⁻ ω in a, ‖U ω - condExpOp P ℱ n U ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal ((2 * K) ^ 2 * P.real a) := by
      have hae_set : (fun ω ↦ ‖U ω - condExpOp P ℱ n U ω‖ₑ ^ (2 : ℝ)) =ᵐ[P.restrict a]
          fun ω ↦ ‖d ω‖ₑ ^ (2 : ℝ) :=
        ae_restrict_of_ae (hd_ae.mono fun ω hω ↦ by simp [hω])
      rw [lintegral_congr_ae hae_set, ← lintegral_congr hsup_enorm,
        lintegral_iSup hm_enorm hmono_enorm]
      refine iSup_le fun M ↦ ?_
      have ht2_int : Integrable (fun ω ↦ trunc M ω ^ 2) P :=
        Integrable.of_bound ((htrunc_meas M).measurable.pow_const 2).aestronglyMeasurable
          ((M : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (htrunc_bdd M ω) 2)
      have hl_eq : ∫⁻ ω in a, ‖trunc M ω‖ₑ ^ (2 : ℝ) ∂P =
          ENNReal.ofReal (∫ ω in a, trunc M ω ^ 2 ∂P) := by
        have hcongr : ∫⁻ ω in a, ENNReal.ofReal (trunc M ω ^ 2) ∂P =
            ∫⁻ ω in a, ‖trunc M ω ^ 2‖ₑ ∂P :=
          lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm
        rw [integral_eq_lintegral_of_nonneg_ae (μ := P.restrict a)
            (Eventually.of_forall fun _ ↦ sq_nonneg _) ht2_int.aestronglyMeasurable.restrict,
          hcongr, ENNReal.ofReal_toReal (ht2_int.integrableOn.2.ne)]
        refine lintegral_congr fun ω ↦ ?_
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two, sq_abs, Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [hl_eq]
      exact ENNReal.ofReal_le_ofReal (hM_bound M)
    rw [bmoAtomOscSq_def, laverage_eq]
    have hPa_eq : (P.restrict a) Set.univ = ENNReal.ofReal (P.real a) := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top P a)]
    rw [hPa_eq]
    calc
      (∫⁻ ω in a, ‖U ω - condExpOp P ℱ n U ω‖ₑ ^ (2 : ℝ) ∂P) / ENNReal.ofReal (P.real a)
        ≤ ENNReal.ofReal ((2 * K) ^ 2 * P.real a) / ENNReal.ofReal (P.real a) :=
          ENNReal.div_le_div_right hset_lint _
      _ = ENNReal.ofReal ((2 * K) ^ 2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hpa_pos).ne'
              ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2 * K) ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast]
          rfl

/-- `H₁`-`BMO` duality bound (`main.tex:86, 259`): if `U ∈ L^1(P)` satisfies
`|𝔼[U g]| ≤ K ‖g‖_{H₁}` for every bounded strongly measurable function `g`, then
`‖U‖_{BMO} ≤ 2 K`. -/
theorem bmoSeminorm_le_of_h1_pairing {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) {U : Ω → ℝ} (hU : Integrable U P)
    {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ g : Ω → ℝ, StronglyMeasurable[mΩ] g → (∃ M : ℝ, ∀ ω, |g ω| ≤ M) →
      |∫ ω, U ω * g ω ∂P| ≤ K * (h1Norm P ℱ g).toReal) :
    bmoSeminorm P ℱ U ≤ ENNReal.ofReal (2 * K) := by
  rw [bmoSeminorm_le_iff]
  exact fun n ω₀ ↦ bmoAtomOscSq_le_of_h1_pairing hℱ hU hK hpair n ω₀

end H1BMODuality

end Papers.arxiv_2212_12080
