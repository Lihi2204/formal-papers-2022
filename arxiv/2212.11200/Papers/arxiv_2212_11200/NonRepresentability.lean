module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.Relaxation

/-!
# Non-representability of the relaxed Braides functional as a double integral

This module derives the two extreme oscillation regimes for `weakLscEnvelope braidesEnergy`
(`essSupEReal u - essInfEReal u ≤ 1 / 2` and `essSupEReal u - essInfEReal u = 1`), evaluates the
relaxed energy on the step functions `stepIndicatorLp 1 t` for `t ∈ (0, 1)`, establishes the
symmetrization identity for double integrals, derives the explicit consistency equations at `0` and
`±1`, and proves that none of `weakLscEnvelope braidesEnergy`, `weakSeqLscEnvelope braidesEnergy`,
`weakLscEnvelopeLp p`, or `weakSeqLscEnvelopeLp p` (`1 ≤ p < ∞`) can be represented as a double
integral `∫_{(0,1)×(0,1)} g(u(x) - u(y)) dx dy` for any integrand `g` valued in `ℝ≥0∞`, `ℝ` (even
restricted to finite-energy functions), or `EReal`, without measurability, evenness, or convexity
assumptions.

## Main declarations

* Unconstrained regime (`essSup u - essInf u ≤ 1 / 2`):
  `braidesConstraint_mean_sub_half`, `braidesCharacFormula_eq_half_of_essOsc_le`,
  `weakLscEnvelope_braidesEnergy_eq_half_of_essOsc_le`, `weakLscEnvelope_braidesEnergy_lpConst`,
  `eq_half_at_zero_of_doubleIntegral_eq`, `eq_half_at_zero_of_integral_eq`.
* Oscillation `= 1` regime and step-function evaluation:
  `braidesConstraint_eq_singleton_of_essOsc_eq_one`,
  `weakLscEnvelope_braidesEnergy_eq_of_essOsc_eq_one`,
  `essSupEReal_sub_essInfEReal_stepIndicatorLp`, `weakLscEnvelope_braidesEnergy_stepIndicatorLp`.
* Symmetrization and consistency equation at `±1`:
  `symmIntegrand`, `symmIntegrand_def`, `symmIntegrand_apply`, `symmIntegrand_neg`,
  `measurable_symmIntegrand`, `doubleIntegral_symmIntegrand`, `integral_symm`,
  `symmIntegrand_one_eq_of_doubleIntegral_eq`, `mean_one_neg_one_eq_of_integral_eq`.
* Non-representability theorems (`ℝ≥0∞`, `ℝ`, and `EReal`):
  `not_exists_doubleIntegral_eq_weakLscEnvelope`,
  `not_exists_doubleIntegral_eq_weakSeqLscEnvelope`,
  `not_exists_doubleIntegral_eq_weakSeqLscEnvelopeLp`,
  `not_exists_doubleIntegral_eq_weakLscEnvelopeLp`,
  `not_exists_integral_eq_weakLscEnvelope_on_finite`, `doubleIntegralEReal`,
  `doubleIntegralEReal_def`, `doubleIntegralEReal_eq_sub_doubleIntegral`,
  `doubleIntegralEReal_lpConst`, `doubleIntegralEReal_stepIndicatorLp`,
  `eq_half_at_zero_of_doubleIntegralEReal_eq`,
  `not_exists_doubleIntegralEReal_eq_weakLscEnvelope`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`, lines 141–194):
  - Line 146 (symmetrization): `symmIntegrand`, `doubleIntegral_symmIntegrand`, `integral_symm`.
  - Lines 148–160 and `\eqref{mezzo}`: `braidesConstraint_mean_sub_half`,
    `braidesCharacFormula_eq_half_of_essOsc_le`,
    `weakLscEnvelope_braidesEnergy_eq_half_of_essOsc_le`.
  - Lines 160–165 and `\eqref{half}`: `weakLscEnvelope_braidesEnergy_lpConst`,
    `eq_half_at_zero_of_doubleIntegral_eq`, `eq_half_at_zero_of_integral_eq`,
    `eq_half_at_zero_of_doubleIntegralEReal_eq`.
  - Lines 167–179 (oscillation `= 1` and step functions):
    `braidesConstraint_eq_singleton_of_essOsc_eq_one`,
    `weakLscEnvelope_braidesEnergy_eq_of_essOsc_eq_one`,
    `essSupEReal_sub_essInfEReal_stepIndicatorLp`, `weakLscEnvelope_braidesEnergy_stepIndicatorLp`.
  - Lines 180–189 and `\eqref{none}`: `symmIntegrand_one_eq_of_doubleIntegral_eq`,
    `mean_one_neg_one_eq_of_integral_eq`, `not_exists_doubleIntegral_eq_weakLscEnvelope`,
    `not_exists_doubleIntegral_eq_weakSeqLscEnvelope`,
    `not_exists_doubleIntegral_eq_weakSeqLscEnvelopeLp`,
    `not_exists_doubleIntegral_eq_weakLscEnvelopeLp`,
    `not_exists_integral_eq_weakLscEnvelope_on_finite`,
    `doubleIntegralEReal`, `not_exists_doubleIntegralEReal_eq_weakLscEnvelope`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Private essential-extrema and arithmetic helpers -/

private lemma essInfEReal_coe_toReal_and_essSupEReal_coe_toReal {u : Lp ℝ 1 unitLebesgue} {r : ℝ}
    (hu : essSupEReal u - essInfEReal u ≤ (r : EReal)) :
    ((essInfEReal u).toReal : EReal) = essInfEReal u ∧
      ((essSupEReal u).toReal : EReal) = essSupEReal u := by
  obtain ⟨a, ha, hb⟩ := essSupEReal_sub_essInfEReal_le_iff.mp hu
  have hinf_ne_bot : essInfEReal u ≠ ⊥ := ((EReal.bot_lt_coe a).trans_le ha).ne'
  have hsup_ne_top : essSupEReal u ≠ ⊤ := (hb.trans_lt (EReal.coe_lt_top (a + r))).ne
  exact ⟨EReal.coe_toReal (essInfEReal_lt_top u).ne hinf_ne_bot,
    EReal.coe_toReal hsup_ne_top (bot_lt_essSupEReal u).ne'⟩

private lemma essInfEReal_le_integral {u : Lp ℝ 1 unitLebesgue} :
    essInfEReal u ≤ ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) := by
  by_cases hbot : essInfEReal u = ⊥
  · rw [hbot]; exact bot_le
  · have hcoe : ((essInfEReal u).toReal : EReal) = essInfEReal u :=
      EReal.coe_toReal (essInfEReal_lt_top u).ne hbot
    have hae : ∀ᵐ x ∂unitLebesgue, (essInfEReal u).toReal ≤ u x := by
      filter_upwards [ae_essInfEReal_le u] with x hx
      rw [← hcoe, EReal.coe_le_coe_iff] at hx
      exact hx
    have hint : (essInfEReal u).toReal ≤ ∫ x, u x ∂unitLebesgue := by
      calc
        (essInfEReal u).toReal = ∫ _ : ℝ, (essInfEReal u).toReal ∂unitLebesgue := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
        _ ≤ ∫ x, u x ∂unitLebesgue :=
          integral_mono_ae (integrable_const _) (L1.integrable_coeFn u) hae
    rw [← hcoe, EReal.coe_le_coe_iff]
    exact hint

private lemma integral_le_essSupEReal {u : Lp ℝ 1 unitLebesgue} :
    ((∫ x, u x ∂unitLebesgue : ℝ) : EReal) ≤ essSupEReal u := by
  by_cases htop : essSupEReal u = ⊤
  · rw [htop]; exact le_top
  · have hcoe : ((essSupEReal u).toReal : EReal) = essSupEReal u :=
      EReal.coe_toReal htop (bot_lt_essSupEReal u).ne'
    have hae : ∀ᵐ x ∂unitLebesgue, u x ≤ (essSupEReal u).toReal := by
      filter_upwards [ae_le_essSupEReal u] with x hx
      rw [← hcoe, EReal.coe_le_coe_iff] at hx
      exact hx
    have hint : ∫ x, u x ∂unitLebesgue ≤ (essSupEReal u).toReal := by
      calc
        ∫ x, u x ∂unitLebesgue ≤ ∫ _ : ℝ, (essSupEReal u).toReal ∂unitLebesgue :=
          integral_mono_ae (L1.integrable_coeFn u) (integrable_const _) hae
        _ = (essSupEReal u).toReal := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [← hcoe, EReal.coe_le_coe_iff]
    exact hint

private lemma step_eval_ratio_eq_alt {t : ℝ} (ht0 : t ≠ 0) (ht1 : 1 - t ≠ 0) :
    (2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t)) =
      (1 / 4 : ℝ) * (t / (1 - t) + (1 - t) / t) := by
  field_simp
  ring

private lemma step_eval_half_ne_third :
    ((2 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) + 1) / (4 * (1 / 2) * (1 - 1 / 2)) : ℝ) ≠
      (2 * (1 / 3 : ℝ) ^ 2 - 2 * (1 / 3) + 1) / (4 * (1 / 3) * (1 - 1 / 3)) := by
  norm_num

/-! ### Unconstrained regime (`essSup u - essInf u ≤ 1 / 2`) -/

/-- When the essential oscillation of `u ∈ L¹(0, 1)` is at most `1 / 2`, the midpoint parameter
`z = ∫ u - 1 / 2` satisfies the admissibility constraint `braidesConstraint u z`. -/
theorem braidesConstraint_mean_sub_half {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u ≤ ((1 / 2 : ℝ) : EReal)) :
    braidesConstraint u (∫ x, u x ∂unitLebesgue - 1 / 2) := by
  obtain ⟨hinf, hsup⟩ := essInfEReal_coe_toReal_and_essSupEReal_coe_toReal hu
  have hosc : (essSupEReal u).toReal - (essInfEReal u).toReal ≤ 1 / 2 := by
    rw [← hinf, ← hsup, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hu
    exact hu
  have hlo : (essInfEReal u).toReal ≤ ∫ x, u x ∂unitLebesgue := by
    have h := essInfEReal_le_integral (u := u)
    rwa [← hinf, EReal.coe_le_coe_iff] at h
  have hhi : ∫ x, u x ∂unitLebesgue ≤ (essSupEReal u).toReal := by
    have h := integral_le_essSupEReal (u := u)
    rwa [← hsup, EReal.coe_le_coe_iff] at h
  rw [braidesConstraint_iff, ← hinf, ← hsup, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨by linarith, by linarith⟩

/-- When `essSupEReal u - essInfEReal u ≤ 1 / 2`, the characterization formula attains its
global minimum `1 / 2`. -/
theorem braidesCharacFormula_eq_half_of_essOsc_le {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u ≤ ((1 / 2 : ℝ) : EReal)) :
    braidesCharacFormula u = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (half_le_braidesCharacFormula u)
  refine (braidesCharacFormula_le_of_braidesConstraint
    (braidesConstraint_mean_sub_half hu)).trans_eq ?_
  congr 1
  ring

/-- When `essSupEReal u - essInfEReal u ≤ 1 / 2`, `weakLscEnvelope braidesEnergy u = 1 / 2`. -/
theorem weakLscEnvelope_braidesEnergy_eq_half_of_essOsc_le {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u ≤ ((1 / 2 : ℝ) : EReal)) :
    weakLscEnvelope braidesEnergy u = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (half_le_weakLscEnvelope_braidesEnergy u)
  rw [weakLscEnvelope_braidesEnergy_eq]
  refine (braidesCharacFormula_le_of_braidesConstraint
    (braidesConstraint_mean_sub_half hu)).trans_eq ?_
  congr 1
  ring

/-- On every constant function `Lp.const 1 unitLebesgue c`, the relaxed functional equals
`1 / 2`. -/
theorem weakLscEnvelope_braidesEnergy_lpConst (c : ℝ) :
    weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) = ((1 / 2 : ℝ) : EReal) := by
  refine weakLscEnvelope_braidesEnergy_eq_half_of_essOsc_le ?_
  rw [essSupEReal_const, essInfEReal_const, ← EReal.coe_sub, sub_self, EReal.coe_zero,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  norm_num

/-- Any `ℝ≥0∞`-valued double-integral functional matching `weakLscEnvelope braidesEnergy` on a
constant function satisfies `g 0 = 1 / 2`, without any measurability or evenness assumptions. -/
theorem eq_half_at_zero_of_doubleIntegral_eq {g : ℝ → ℝ≥0∞} {c : ℝ}
    (h : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) =
      doubleIntegral g (Lp.const 1 unitLebesgue c)) :
    g 0 = (1 / 2 : ℝ≥0∞) := by
  rw [weakLscEnvelope_braidesEnergy_lpConst, doubleIntegral_lpConst] at h
  have hcoe : ((ENNReal.ofReal (1 / 2) : ℝ≥0∞) : EReal) = ((g 0 : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)]
    exact h
  rw [EReal.coe_ennreal_eq_coe_ennreal_iff] at hcoe
  rw [← hcoe, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num [one_div]

/-- Any real-valued double-integral functional matching `weakLscEnvelope braidesEnergy` on a
constant function satisfies `g 0 = 1 / 2`. -/
theorem eq_half_at_zero_of_integral_eq {g : ℝ → ℝ} {c : ℝ}
    (h : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) =
      ((∫ p : ℝ × ℝ, g ((Lp.const 1 unitLebesgue c) p.1 - (Lp.const 1 unitLebesgue c) p.2)
        ∂(unitLebesgue.prod unitLebesgue) : ℝ) : EReal)) :
    g 0 = 1 / 2 := by
  rw [weakLscEnvelope_braidesEnergy_lpConst, integral_comp_sub_lpConst, EReal.coe_eq_coe_iff] at h
  exact h.symm

/-! ### Exact oscillation `= 1` regime and step-function evaluation -/

/-- When `essSupEReal u - essInfEReal u = 1`, both essential extrema are finite and the
admissible constraint set reduces to the singleton `{(essInfEReal u).toReal}`. -/
theorem braidesConstraint_eq_singleton_of_essOsc_eq_one {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u = 1) :
    ((essInfEReal u).toReal : EReal) = essInfEReal u ∧
      ((essSupEReal u).toReal : EReal) = essSupEReal u ∧
      {z : ℝ | braidesConstraint u z} = {(essInfEReal u).toReal} := by
  obtain ⟨hinf, hsup⟩ := essInfEReal_coe_toReal_and_essSupEReal_coe_toReal (r := 1)
    (by rw [EReal.coe_one]; exact hu.le)
  have hdiff : (essSupEReal u).toReal - (essInfEReal u).toReal = 1 := by
    rw [← hinf, ← hsup, ← EReal.coe_sub, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hu
    exact hu
  refine ⟨hinf, hsup, ?_⟩
  let i : ℝ := (essInfEReal u).toReal
  let s : ℝ := (essSupEReal u).toReal
  change {z : ℝ | braidesConstraint u z} = {i}
  ext z
  simp only [Set.mem_ofPred_eq, braidesConstraint_iff, Set.mem_singleton_iff]
  rw [← hinf, ← hsup, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  change z ≤ i ∧ s ≤ z + 1 ↔ z = i
  have hdiff' : s - i = 1 := hdiff
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun hz ↦ ⟨by linarith, by linarith⟩⟩

/-- When `essSupEReal u - essInfEReal u = 1`, the relaxed energy collapses to the single value
`(∫ u - essInf u)² + (∫ u - essSup u)²`. -/
theorem weakLscEnvelope_braidesEnergy_eq_of_essOsc_eq_one {u : Lp ℝ 1 unitLebesgue}
    (hu : essSupEReal u - essInfEReal u = 1) :
    weakLscEnvelope braidesEnergy u =
      (((∫ x, u x ∂unitLebesgue - (essInfEReal u).toReal) ^ 2 +
        (∫ x, u x ∂unitLebesgue - (essSupEReal u).toReal) ^ 2 : ℝ) : EReal) := by
  obtain ⟨hinf, hsup, hset⟩ := braidesConstraint_eq_singleton_of_essOsc_eq_one hu
  have hdiff : (essSupEReal u).toReal - (essInfEReal u).toReal = 1 := by
    rw [← hinf, ← hsup, ← EReal.coe_sub, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hu
    exact hu
  rw [weakLscEnvelope_braidesEnergy_eq, braidesCharacFormula_def, hset, Set.image_singleton,
    sInf_singleton]
  congr 1
  rw [show (essSupEReal u).toReal = (essInfEReal u).toReal + 1 by linarith]
  ring

/-- For `t ∈ (0, 1)`, the step function `stepIndicatorLp 1 t` has essential oscillation `1`. -/
theorem essSupEReal_sub_essInfEReal_stepIndicatorLp {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    essSupEReal (stepIndicatorLp 1 t) - essInfEReal (stepIndicatorLp 1 t) = 1 := by
  rw [essSupEReal_stepIndicatorLp ht, essInfEReal_stepIndicatorLp ht, sub_zero]

/-- For `t ∈ (0, 1)`, `weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) = 2t² - 2t + 1`. -/
theorem weakLscEnvelope_braidesEnergy_stepIndicatorLp {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) =
      ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) := by
  rw [weakLscEnvelope_braidesEnergy_eq_of_essOsc_eq_one
      (essSupEReal_sub_essInfEReal_stepIndicatorLp ht),
    integral_stepIndicatorLp (Set.Ioo_subset_Icc_self ht),
    essInfEReal_stepIndicatorLp ht, essSupEReal_stepIndicatorLp ht]
  congr 1
  norm_num
  ring

/-! ### Symmetrization and consistency equation at `±1` -/

/-- The symmetrized integrand `z ↦ (g z + g (-z)) / 2` in `ℝ≥0∞`. -/
def symmIntegrand (g : ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  (g z + g (-z)) / 2

/-- Function-level definitional unfolding of `symmIntegrand`. -/
theorem symmIntegrand_def (g : ℝ → ℝ≥0∞) :
    symmIntegrand g = fun z ↦ (g z + g (-z)) / 2 := by rfl

/-- Pointwise evaluation of `symmIntegrand`. -/
@[simp, grind =]
theorem symmIntegrand_apply (g : ℝ → ℝ≥0∞) (z : ℝ) :
    symmIntegrand g z = (g z + g (-z)) / 2 := by rfl

/-- `symmIntegrand g` is even. -/
theorem symmIntegrand_neg (g : ℝ → ℝ≥0∞) (z : ℝ) :
    symmIntegrand g (-z) = symmIntegrand g z := by
  simp only [symmIntegrand_apply, neg_neg, add_comm]

/-- If `g : ℝ → ℝ≥0∞` is Borel measurable, then so is `symmIntegrand g`. -/
theorem measurable_symmIntegrand {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (symmIntegrand g) := by
  rw [symmIntegrand_def]
  exact (hg.add (hg.comp measurable_neg)).div_const 2

/-- Replacing a measurable `g : ℝ → ℝ≥0∞` by its symmetrization `symmIntegrand g` preserves
`doubleIntegral g u` for every `u ∈ L¹(0, 1)`. -/
theorem doubleIntegral_symmIntegrand {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (u : Lp ℝ 1 unitLebesgue) :
    doubleIntegral (symmIntegrand g) u = doubleIntegral g u := by
  let u' : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu' : ⇑u =ᵐ[unitLebesgue] u' := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ g (u' p.1 - u' p.2)
  have hf_meas : Measurable f :=
    hg.comp ((hu'_meas.comp measurable_fst).sub (hu'_meas.comp measurable_snd))
  have hswap : ∫⁻ p : ℝ × ℝ, f (Prod.swap p) ∂(unitLebesgue.prod unitLebesgue) =
      ∫⁻ p : ℝ × ℝ, f p ∂(unitLebesgue.prod unitLebesgue) :=
    (Measure.measurePreserving_swap (μ := unitLebesgue) (ν := unitLebesgue)).lintegral_comp_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding f
  have hsymm_eq : (fun p : ℝ × ℝ ↦ symmIntegrand g (u' p.1 - u' p.2)) =
      fun p : ℝ × ℝ ↦ (f p + f (Prod.swap p)) * 2⁻¹ := by
    ext p
    rw [symmIntegrand_apply, div_eq_mul_inv]
    simp only [f, Prod.fst_swap, Prod.snd_swap, neg_sub]
  rw [doubleIntegral_congr_fun_ae (symmIntegrand g) hu',
    doubleIntegral_congr_fun_ae g hu']
  congr 1
  have hsum_meas : Measurable (fun p : ℝ × ℝ ↦ f p + f (Prod.swap p)) :=
    hf_meas.add (hf_meas.comp measurable_swap)
  rw [hsymm_eq, lintegral_mul_const _ hsum_meas,
    lintegral_add_left hf_meas (fun p ↦ f (Prod.swap p)), hswap, add_mul, ← div_eq_mul_inv,
    ENNReal.add_halves]

/-- Symmetrizing a real integrand `g` preserves `∫ g(u(x) - u(y)) dx dy` whenever `g(u(x) - u(y))`
is integrable on `(0, 1) × (0, 1)`. -/
theorem integral_symm {g : ℝ → ℝ} {u : Lp ℝ 1 unitLebesgue}
    (hg : Integrable (fun p : ℝ × ℝ ↦ g (u p.1 - u p.2)) (unitLebesgue.prod unitLebesgue)) :
    ∫ p : ℝ × ℝ, (g (u p.1 - u p.2) + g (-(u p.1 - u p.2))) / 2
        ∂(unitLebesgue.prod unitLebesgue) =
      ∫ p : ℝ × ℝ, g (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ g (u p.1 - u p.2)
  have hswap_mp : MeasurePreserving (⇑(MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)))
      (unitLebesgue.prod unitLebesgue) (unitLebesgue.prod unitLebesgue) :=
    Measure.measurePreserving_swap
  have hf_swap_int : Integrable (fun p : ℝ × ℝ ↦ f (Prod.swap p))
      (unitLebesgue.prod unitLebesgue) :=
    (hswap_mp.integrable_comp_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr hg
  have hf_swap_eq : ∫ p : ℝ × ℝ, f (Prod.swap p) ∂(unitLebesgue.prod unitLebesgue) =
      ∫ p : ℝ × ℝ, f p ∂(unitLebesgue.prod unitLebesgue) :=
    hswap_mp.integral_comp' f
  have hfun : (fun p : ℝ × ℝ ↦ (g (u p.1 - u p.2) + g (-(u p.1 - u p.2))) / 2) =
      fun p : ℝ × ℝ ↦ (f p + f (Prod.swap p)) / 2 := by
    ext p
    simp only [f, Prod.fst_swap, Prod.snd_swap, neg_sub]
  rw [hfun, integral_div, integral_add hg hf_swap_int, hf_swap_eq]
  ring

/-- Consistency equation at `±1`: if an arbitrary `g : ℝ → ℝ≥0∞` matches
`weakLscEnvelope braidesEnergy` on a constant function and on `stepIndicatorLp 1 t` (`t ∈ (0, 1)`),
then `(g 1 + g (-1)) / 2` equals `(2t² - 2t + 1) / (4t(1 - t))`. -/
theorem symmIntegrand_one_eq_of_doubleIntegral_eq {g : ℝ → ℝ≥0∞} {c t : ℝ}
    (ht : t ∈ Set.Ioo 0 1)
    (h0 : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) =
      doubleIntegral g (Lp.const 1 unitLebesgue c))
    (ht_eq : weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) =
      doubleIntegral g (stepIndicatorLp 1 t)) :
    (g 1 + g (-1)) / 2 = ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t))) ∧
      (g 1 + g (-1)) / 2 = ENNReal.ofReal ((1 / 4 : ℝ) * (t / (1 - t) + (1 - t) / t)) := by
  have hg0 : g 0 = (1 / 2 : ℝ≥0∞) := eq_half_at_zero_of_doubleIntegral_eq h0
  rw [weakLscEnvelope_braidesEnergy_stepIndicatorLp ht,
    doubleIntegral_stepIndicatorLp g (Set.Ioo_subset_Icc_self ht), hg0] at ht_eq
  have ht_pos : 0 < t := ht.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hnum_pos : 0 < 2 * t ^ 2 - 2 * t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hsq_eq : t ^ 2 + (1 - t) ^ 2 = 2 * t ^ 2 - 2 * t + 1 := by ring
  have hlhs : ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) =
      ((ENNReal.ofReal (2 * t ^ 2 - 2 * t + 1) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnum_pos.le]
  rw [hlhs, hsq_eq, EReal.coe_ennreal_eq_coe_ennreal_iff] at ht_eq
  have hhalf_eq : ENNReal.ofReal (2 * t ^ 2 - 2 * t + 1) * (1 / 2 : ℝ≥0∞) =
      ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), one_div, div_eq_mul_inv]
    congr 1
    norm_num
  have hsum_halves :
      ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) +
          ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) =
        ENNReal.ofReal (2 * t ^ 2 - 2 * t + 1) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hcross_eq :
      ENNReal.ofReal (t * (1 - t)) * g 1 + ENNReal.ofReal (t * (1 - t)) * g (-1) =
        ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) := by
    have hadd :
        ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) +
            (ENNReal.ofReal (t * (1 - t)) * g 1 + ENNReal.ofReal (t * (1 - t)) * g (-1)) =
          ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) +
            ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) := by
      calc
        ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) +
            (ENNReal.ofReal (t * (1 - t)) * g 1 + ENNReal.ofReal (t * (1 - t)) * g (-1))
          = ENNReal.ofReal (2 * t ^ 2 - 2 * t + 1) * (1 / 2 : ℝ≥0∞) +
              ENNReal.ofReal (t * (1 - t)) * g 1 + ENNReal.ofReal (t * (1 - t)) * g (-1) := by
            rw [hhalf_eq, add_assoc]
        _ = ENNReal.ofReal (2 * t ^ 2 - 2 * t + 1) := ht_eq.symm
        _ = ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) +
              ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) := hsum_halves.symm
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hadd
  have hmul :
      ENNReal.ofReal (2 * t * (1 - t)) * ((g 1 + g (-1)) / 2) =
        ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) := by
    have h2 : ENNReal.ofReal (2 * t * (1 - t)) =
        ENNReal.ofReal (t * (1 - t)) * 2 := by
      rw [show 2 * t * (1 - t) = (t * (1 - t)) * 2 by ring,
        ENNReal.ofReal_mul (mul_pos ht_pos h1t_pos).le]
      norm_num
    calc
      ENNReal.ofReal (2 * t * (1 - t)) * ((g 1 + g (-1)) / 2)
        = ENNReal.ofReal (t * (1 - t)) * (2 * ((g 1 + g (-1)) / 2)) := by
          rw [h2, mul_assoc]
      _ = ENNReal.ofReal (t * (1 - t)) * (g 1 + g (-1)) := by
          rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ = ENNReal.ofReal (t * (1 - t)) * g 1 + ENNReal.ofReal (t * (1 - t)) * g (-1) := by
          rw [mul_add]
      _ = ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) := hcross_eq
  have hden_pos : 0 < 2 * t * (1 - t) := by positivity
  have hden_ne_zero : ENNReal.ofReal (2 * t * (1 - t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hden_pos).ne'
  have hres : (g 1 + g (-1)) / 2 =
      ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t))) := by
    calc
      (g 1 + g (-1)) / 2
        = (ENNReal.ofReal (2 * t * (1 - t)))⁻¹ *
            (ENNReal.ofReal (2 * t * (1 - t)) * ((g 1 + g (-1)) / 2)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hden_ne_zero ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / 2) / ENNReal.ofReal (2 * t * (1 - t)) := by
          rw [hmul, mul_comm, ← div_eq_mul_inv]
      _ = ENNReal.ofReal (((2 * t ^ 2 - 2 * t + 1) / 2) / (2 * t * (1 - t))) := by
          rw [ENNReal.ofReal_div_of_pos hden_pos]
      _ = ENNReal.ofReal ((2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t))) := by
          rw [div_div, show (2 : ℝ) * (2 * t * (1 - t)) = 4 * t * (1 - t) by ring]
  exact ⟨hres, hres.trans (congrArg ENNReal.ofReal (step_eval_ratio_eq_alt ht_pos.ne' h1t_pos.ne'))⟩

/-- Real-valued consistency equation at `±1`: if `g : ℝ → ℝ` represents
`weakLscEnvelope braidesEnergy` on a constant function and on `stepIndicatorLp 1 t` (`t ∈ (0, 1)`),
then `(g 1 + g (-1)) / 2 = (2t² - 2t + 1) / (4t(1 - t))`. -/
theorem mean_one_neg_one_eq_of_integral_eq {g : ℝ → ℝ} {c t : ℝ}
    (ht : t ∈ Set.Ioo 0 1)
    (h0 : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) =
      ((∫ p : ℝ × ℝ, g ((Lp.const 1 unitLebesgue c) p.1 - (Lp.const 1 unitLebesgue c) p.2)
        ∂(unitLebesgue.prod unitLebesgue) : ℝ) : EReal))
    (ht_eq : weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) =
      ((∫ p : ℝ × ℝ, g ((stepIndicatorLp 1 t) p.1 - (stepIndicatorLp 1 t) p.2)
        ∂(unitLebesgue.prod unitLebesgue) : ℝ) : EReal)) :
    (g 1 + g (-1)) / 2 = (2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t)) ∧
      (g 1 + g (-1)) / 2 = (1 / 4 : ℝ) * (t / (1 - t) + (1 - t) / t) := by
  have hg0 : g 0 = 1 / 2 := eq_half_at_zero_of_integral_eq h0
  rw [weakLscEnvelope_braidesEnergy_stepIndicatorLp ht,
    integral_comp_sub_stepIndicatorLp g (Set.Ioo_subset_Icc_self ht), hg0,
    EReal.coe_eq_coe_iff] at ht_eq
  have ht0 : t ≠ 0 := ht.1.ne'
  have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hmain : (g 1 + g (-1)) / 2 = (2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t)) := by
    field_simp
    linarith
  exact ⟨hmain, hmain.trans (step_eval_ratio_eq_alt ht0 ht1)⟩

/-! ### Non-representability theorems (`ℝ≥0∞`, `ℝ`, and `EReal`) -/

/-- No function `g : ℝ → ℝ≥0∞` can represent `weakLscEnvelope braidesEnergy` on `L¹(0, 1)` as
`u ↦ ∫_{(0,1)×(0,1)} g(u(x) - u(y)) dx dy`, even without measurability or evenness assumptions. -/
theorem not_exists_doubleIntegral_eq_weakLscEnvelope :
    ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ 1 unitLebesgue,
      weakLscEnvelope braidesEnergy u = doubleIntegral g u := by
  rintro ⟨g, hg⟩
  have h1 := (symmIntegrand_one_eq_of_doubleIntegral_eq (t := 1 / 2)
    (by norm_num) (hg (Lp.const 1 unitLebesgue 0)) (hg (stepIndicatorLp 1 (1 / 2)))).1
  have h2 := (symmIntegrand_one_eq_of_doubleIntegral_eq (t := 1 / 3)
    (by norm_num) (hg (Lp.const 1 unitLebesgue 0)) (hg (stepIndicatorLp 1 (1 / 3)))).1
  have heq := h1.symm.trans h2
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at heq
  exact step_eval_half_ne_third heq

/-- No function `g : ℝ → ℝ≥0∞` can represent the sequential weak-$L^1$ envelope
`weakSeqLscEnvelope braidesEnergy` as a double integral. -/
theorem not_exists_doubleIntegral_eq_weakSeqLscEnvelope :
    ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ 1 unitLebesgue,
      weakSeqLscEnvelope braidesEnergy u = doubleIntegral g u := by
  rintro ⟨g, hg⟩
  refine not_exists_doubleIntegral_eq_weakLscEnvelope ⟨g, fun u ↦ ?_⟩
  rw [weakLscEnvelope_braidesEnergy_eq, ← weakSeqLscEnvelope_braidesEnergy_eq]
  exact hg u

/-- For every `1 ≤ p < ∞`, no function `g : ℝ → ℝ≥0∞` can represent the sequential weak-$L^p$
envelope `weakSeqLscEnvelopeLp p braidesEnergy` as a double integral. -/
theorem not_exists_doubleIntegral_eq_weakSeqLscEnvelopeLp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ p unitLebesgue,
      weakSeqLscEnvelopeLp p
          (fun w ↦ braidesEnergy (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) w)) u =
        doubleIntegral g (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) := by
  rintro ⟨g, hg⟩
  have hconst0 : Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) (Lp.const p unitLebesgue (0 : ℝ)) =
      Lp.const 1 unitLebesgue (0 : ℝ) :=
    Lp.ext ((Filter.EventuallyEq.of_eq
      (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (Fact.out : 1 ≤ p) _)).trans
      ((Lp.coeFn_const p unitLebesgue (0 : ℝ)).trans
        (Lp.coeFn_const 1 unitLebesgue (0 : ℝ)).symm))
  have h0 : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue (0 : ℝ)) =
      doubleIntegral g (Lp.const 1 unitLebesgue (0 : ℝ)) := by
    have h := hg (Lp.const p unitLebesgue (0 : ℝ))
    rwa [weakSeqLscEnvelopeLp_braidesEnergy_eq hp, ← weakLscEnvelope_braidesEnergy_eq,
      hconst0] at h
  have hstep (t : ℝ) : weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) =
      doubleIntegral g (stepIndicatorLp 1 t) := by
    have h := hg (stepIndicatorLp p t)
    rwa [weakSeqLscEnvelopeLp_braidesEnergy_eq hp, ← weakLscEnvelope_braidesEnergy_eq,
      lpToL1CLM_stepIndicatorLp] at h
  have h1 := (symmIntegrand_one_eq_of_doubleIntegral_eq (t := 1 / 2)
    (by norm_num) h0 (hstep (1 / 2))).1
  have h2 := (symmIntegrand_one_eq_of_doubleIntegral_eq (t := 1 / 3)
    (by norm_num) h0 (hstep (1 / 3))).1
  have heq := h1.symm.trans h2
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at heq
  exact step_eval_half_ne_third heq

/-- For every `1 ≤ p < ∞`, no function `g : ℝ → ℝ≥0∞` can represent the topological weak-$L^p$
envelope `weakLscEnvelopeLp p braidesEnergy` as a double integral. -/
theorem not_exists_doubleIntegral_eq_weakLscEnvelopeLp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ¬ ∃ g : ℝ → ℝ≥0∞, ∀ u : Lp ℝ p unitLebesgue,
      weakLscEnvelopeLp p
          (fun w ↦ braidesEnergy (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) w)) u =
        doubleIntegral g (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) := by
  rintro ⟨g, hg⟩
  refine not_exists_doubleIntegral_eq_weakSeqLscEnvelopeLp hp ⟨g, fun u ↦ ?_⟩
  rw [weakSeqLscEnvelopeLp_braidesEnergy_eq hp, ← weakLscEnvelopeLp_braidesEnergy_eq hp]
  exact hg u

/-- No real-valued function `g : ℝ → ℝ` can represent `weakLscEnvelope braidesEnergy` even when
restricted to the finite-energy domain `weakLscEnvelope braidesEnergy u < ⊤`. -/
theorem not_exists_integral_eq_weakLscEnvelope_on_finite :
    ¬ ∃ g : ℝ → ℝ, ∀ u : Lp ℝ 1 unitLebesgue,
      weakLscEnvelope braidesEnergy u < ⊤ →
        weakLscEnvelope braidesEnergy u =
          ((∫ p : ℝ × ℝ, g (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ) : EReal) := by
  rintro ⟨g, hg⟩
  have h0 : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue 0) =
      ((∫ p : ℝ × ℝ, g ((Lp.const 1 unitLebesgue 0) p.1 - (Lp.const 1 unitLebesgue 0) p.2)
        ∂(unitLebesgue.prod unitLebesgue) : ℝ) : EReal) :=
    hg _ (by rw [weakLscEnvelope_braidesEnergy_lpConst]; exact EReal.coe_lt_top _)
  have hstep {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
      weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) =
        ((∫ p : ℝ × ℝ, g ((stepIndicatorLp 1 t) p.1 - (stepIndicatorLp 1 t) p.2)
          ∂(unitLebesgue.prod unitLebesgue) : ℝ) : EReal) :=
    hg _ (by rw [weakLscEnvelope_braidesEnergy_stepIndicatorLp ht]; exact EReal.coe_lt_top _)
  have h1 := (mean_one_neg_one_eq_of_integral_eq (t := 1 / 2)
    (by norm_num) h0 (hstep (by norm_num))).1
  have h2 := (mean_one_neg_one_eq_of_integral_eq (t := 1 / 3)
    (by norm_num) h0 (hstep (by norm_num))).1
  exact step_eval_half_ne_third (h1.symm.trans h2)

/-- Extended-real double integral `∫ g(u(x) - u(y))⁺ - ∫ g(u(x) - u(y))⁻` for arbitrary
`g : ℝ → EReal` (allowing `⊥` and `⊤`). -/
def doubleIntegralEReal (g : ℝ → EReal) (u : Lp ℝ 1 unitLebesgue) : EReal :=
  ((∫⁻ p : ℝ × ℝ, (g (u p.1 - u p.2)).toENNReal
      ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) -
    ((∫⁻ p : ℝ × ℝ, (-g (u p.1 - u p.2)).toENNReal
      ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal)

/-- Function-level definitional unfolding of `doubleIntegralEReal`. -/
theorem doubleIntegralEReal_def (g : ℝ → EReal) :
    doubleIntegralEReal g = fun u : Lp ℝ 1 unitLebesgue ↦
      ((∫⁻ p : ℝ × ℝ, (g (u p.1 - u p.2)).toENNReal
          ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) -
        ((∫⁻ p : ℝ × ℝ, (-g (u p.1 - u p.2)).toENNReal
          ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) := by
  rfl

/-- Decomposition of `doubleIntegralEReal` as the difference of `doubleIntegral` of positive and
negative parts. -/
theorem doubleIntegralEReal_eq_sub_doubleIntegral (g : ℝ → EReal) (u : Lp ℝ 1 unitLebesgue) :
    doubleIntegralEReal g u =
      doubleIntegral (fun z ↦ (g z).toENNReal) u -
        doubleIntegral (fun z ↦ (-g z).toENNReal) u := by
  rw [doubleIntegralEReal_def, doubleIntegral_eq_coe_lintegral, doubleIntegral_eq_coe_lintegral]

private lemma ereal_coe_toENNReal_sub_neg (x : EReal) :
    ((x.toENNReal : ℝ≥0∞) : EReal) - (((-x).toENNReal : ℝ≥0∞) : EReal) = x := by
  induction x with
  | bot => simp
  | top => simp
  | coe r =>
    rcases le_total 0 r with hr | hr
    · have hneg : (-((r : ℝ) : EReal)).toENNReal = 0 := by
        rw [← EReal.coe_neg, EReal.toENNReal_eq_zero_iff, EReal.coe_nonpos]
        linarith
      rw [hneg, EReal.coe_ennreal_zero, sub_zero, EReal.real_coe_toENNReal,
        EReal.coe_ennreal_ofReal, max_eq_left hr]
    · have hpos : ((r : ℝ) : EReal).toENNReal = 0 := by
        rw [EReal.toENNReal_eq_zero_iff, EReal.coe_nonpos]
        exact hr
      rw [hpos, EReal.coe_ennreal_zero, zero_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hr), EReal.coe_neg, neg_neg]

/-- Evaluation of `doubleIntegralEReal` on any constant function `Lp.const 1 unitLebesgue c`. -/
theorem doubleIntegralEReal_lpConst (g : ℝ → EReal) (c : ℝ) :
    doubleIntegralEReal g (Lp.const 1 unitLebesgue c) = g 0 := by
  rw [doubleIntegralEReal_eq_sub_doubleIntegral, doubleIntegral_lpConst, doubleIntegral_lpConst]
  exact ereal_coe_toENNReal_sub_neg (g 0)

/-- Evaluation of `doubleIntegralEReal` on `stepIndicatorLp 1 t` for `t ∈ [0, 1]`. -/
theorem doubleIntegralEReal_stepIndicatorLp (g : ℝ → EReal) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    doubleIntegralEReal g (stepIndicatorLp 1 t) =
      ((ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * (g 0).toENNReal +
        ENNReal.ofReal (t * (1 - t)) * (g 1).toENNReal +
        ENNReal.ofReal (t * (1 - t)) * (g (-1)).toENNReal : ℝ≥0∞) : EReal) -
      ((ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * (-g 0).toENNReal +
        ENNReal.ofReal (t * (1 - t)) * (-g 1).toENNReal +
        ENNReal.ofReal (t * (1 - t)) * (-g (-1)).toENNReal : ℝ≥0∞) : EReal) := by
  rw [doubleIntegralEReal_eq_sub_doubleIntegral, doubleIntegral_stepIndicatorLp _ ht,
    doubleIntegral_stepIndicatorLp _ ht]

/-- Any `EReal`-valued double-integral functional matching `weakLscEnvelope braidesEnergy` on a
constant function satisfies `g 0 = 1 / 2`. -/
theorem eq_half_at_zero_of_doubleIntegralEReal_eq {g : ℝ → EReal} {c : ℝ}
    (h : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) =
      doubleIntegralEReal g (Lp.const 1 unitLebesgue c)) :
    g 0 = ((1 / 2 : ℝ) : EReal) := by
  rw [weakLscEnvelope_braidesEnergy_lpConst, doubleIntegralEReal_lpConst] at h
  exact h.symm

private lemma ereal_mean_one_neg_one_of_doubleIntegralEReal_eq {g : ℝ → EReal} {c t : ℝ}
    (ht : t ∈ Set.Ioo 0 1)
    (h0 : weakLscEnvelope braidesEnergy (Lp.const 1 unitLebesgue c) =
      doubleIntegralEReal g (Lp.const 1 unitLebesgue c))
    (ht_eq : weakLscEnvelope braidesEnergy (stepIndicatorLp 1 t) =
      doubleIntegralEReal g (stepIndicatorLp 1 t)) :
    ((g 1).toReal + (g (-1)).toReal) / 2 = (2 * t ^ 2 - 2 * t + 1) / (4 * t * (1 - t)) := by
  have hg0 : g 0 = ((1 / 2 : ℝ) : EReal) := eq_half_at_zero_of_doubleIntegralEReal_eq h0
  rw [weakLscEnvelope_braidesEnergy_stepIndicatorLp ht,
    doubleIntegralEReal_stepIndicatorLp g (Set.Ioo_subset_Icc_self ht)] at ht_eq
  let A : ℝ≥0∞ := ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * (g 0).toENNReal +
    ENNReal.ofReal (t * (1 - t)) * (g 1).toENNReal +
    ENNReal.ofReal (t * (1 - t)) * (g (-1)).toENNReal
  let B : ℝ≥0∞ := ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * (-g 0).toENNReal +
    ENNReal.ofReal (t * (1 - t)) * (-g 1).toENNReal +
    ENNReal.ofReal (t * (1 - t)) * (-g (-1)).toENNReal
  have ht_pos : 0 < t := ht.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hcross_pos : ENNReal.ofReal (t * (1 - t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos ht_pos h1t_pos)).ne'
  have hB_ne_top : B ≠ ⊤ := by
    intro hB
    have hbot : ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) = ⊥ := by
      change ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) = (A : EReal) - (B : EReal) at ht_eq
      rw [hB, EReal.coe_ennreal_top, EReal.sub_top] at ht_eq
      exact ht_eq
    exact EReal.coe_ne_bot _ hbot
  have hA_ne_top : A ≠ ⊤ := by
    intro hA
    have hB_ereal : (B : EReal) ≠ ⊤ := fun htop ↦
      hB_ne_top (by simpa only [EReal.coe_ennreal_top] using EReal.coe_ennreal_eq_top_iff.mp htop)
    have htop : ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) = ⊤ := by
      change ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) = (A : EReal) - (B : EReal) at ht_eq
      rw [hA, EReal.coe_ennreal_top, EReal.top_sub hB_ereal] at ht_eq
      exact ht_eq
    exact EReal.coe_ne_top _ htop
  have hfin_of_mul_ne_top {x : EReal} (hx1 : x.toENNReal ≠ ⊤) (hx2 : (-x).toENNReal ≠ ⊤) :
      ((x.toReal : ℝ) : EReal) = x := by
    refine EReal.coe_toReal (fun htop ↦ hx1 ?_) (fun hbot ↦ hx2 ?_)
    · rw [htop, EReal.toENNReal_top]
    · rw [hbot, show -(⊥ : EReal) = ⊤ by simp, EReal.toENNReal_top]
  have hg1_pos_ne_top : (g 1).toENNReal ≠ ⊤ := fun htop ↦
    hA_ne_top (by simp [A, htop, hcross_pos])
  have hgn1_pos_ne_top : (g (-1)).toENNReal ≠ ⊤ := fun htop ↦
    hA_ne_top (by simp [A, htop, hcross_pos])
  have hg1_neg_ne_top : (-g 1).toENNReal ≠ ⊤ := fun htop ↦
    hB_ne_top (by simp [B, htop, hcross_pos])
  have hgn1_neg_ne_top : (-g (-1)).toENNReal ≠ ⊤ := fun htop ↦
    hB_ne_top (by simp [B, htop, hcross_pos])
  have h1_fin : ((g 1).toReal : EReal) = g 1 :=
    hfin_of_mul_ne_top hg1_pos_ne_top hg1_neg_ne_top
  have hn1_fin : ((g (-1)).toReal : EReal) = g (-1) :=
    hfin_of_mul_ne_top hgn1_pos_ne_top hgn1_neg_ne_top
  have hA_real : A.toReal = (t ^ 2 + (1 - t) ^ 2) * (1 / 2 : ℝ) +
      (t * (1 - t)) * ((g 1).toENNReal).toReal + (t * (1 - t)) * ((g (-1)).toENNReal).toReal := by
    have hg0_pos : (g 0).toENNReal = ENNReal.ofReal (1 / 2) := by
      rw [hg0, EReal.real_coe_toENNReal]
    rw [show A = ENNReal.ofReal (t ^ 2 + (1 - t) ^ 2) * ENNReal.ofReal (1 / 2) +
        ENNReal.ofReal (t * (1 - t)) * (g 1).toENNReal +
        ENNReal.ofReal (t * (1 - t)) * (g (-1)).toENNReal by simp only [A, hg0_pos]]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_pos_ne_top⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn1_pos_ne_top),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_pos_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (mul_pos ht_pos h1t_pos).le]
  have hB_real : B.toReal = (t * (1 - t)) * ((-g 1).toENNReal).toReal +
      (t * (1 - t)) * ((-g (-1)).toENNReal).toReal := by
    have hg0_neg : (-g 0).toENNReal = 0 := by
      rw [hg0, ← EReal.coe_neg, EReal.toENNReal_eq_zero_iff, EReal.coe_nonpos]; norm_num
    rw [show B = ENNReal.ofReal (t * (1 - t)) * (-g 1).toENNReal +
        ENNReal.ofReal (t * (1 - t)) * (-g (-1)).toENNReal by
      simp only [B, hg0_neg, mul_zero, zero_add]]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_neg_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn1_neg_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos ht_pos h1t_pos).le]
  have hdiff_coe (r : ℝ) :
      (((r : EReal).toENNReal).toReal - (((- (r : EReal)).toENNReal).toReal)) = r := by
    rcases le_total 0 r with hr | hr
    · have hneg : (-((r : ℝ) : EReal)).toENNReal = 0 := by
        rw [← EReal.coe_neg, EReal.toENNReal_eq_zero_iff, EReal.coe_nonpos]; linarith
      rw [EReal.real_coe_toENNReal, hneg, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_ofReal hr]
    · have hpos : ((r : ℝ) : EReal).toENNReal = 0 := by
        rw [EReal.toENNReal_eq_zero_iff, EReal.coe_nonpos]; exact hr
      rw [hpos, ENNReal.toReal_zero, zero_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hr), neg_neg]
  have hr1 : ((g 1).toENNReal).toReal - ((-g 1).toENNReal).toReal = (g 1).toReal := by
    simpa only [h1_fin] using hdiff_coe (g 1).toReal
  have hrn1 : ((g (-1)).toENNReal).toReal - ((-g (-1)).toENNReal).toReal = (g (-1)).toReal := by
    simpa only [hn1_fin] using hdiff_coe (g (-1)).toReal
  change ((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal) = (A : EReal) - (B : EReal) at ht_eq
  rw [← EReal.coe_ennreal_toReal hA_ne_top, ← EReal.coe_ennreal_toReal hB_ne_top,
     ← EReal.coe_sub, EReal.coe_eq_coe_iff, hA_real, hB_real] at ht_eq
  have ht0 : t ≠ 0 := ht_pos.ne'
  have ht1 : 1 - t ≠ 0 := h1t_pos.ne'
  field_simp
  nlinarith [ht_eq, hr1, hrn1]

/-- No extended-real function `g : ℝ → EReal` can represent `weakLscEnvelope braidesEnergy` via
`doubleIntegralEReal g`. -/
theorem not_exists_doubleIntegralEReal_eq_weakLscEnvelope :
    ¬ ∃ g : ℝ → EReal, ∀ u : Lp ℝ 1 unitLebesgue,
      weakLscEnvelope braidesEnergy u = doubleIntegralEReal g u := by
  rintro ⟨g, hg⟩
  have h1 := ereal_mean_one_neg_one_of_doubleIntegralEReal_eq (t := 1 / 2)
    (by norm_num) (hg (Lp.const 1 unitLebesgue 0)) (hg (stepIndicatorLp 1 (1 / 2)))
  have h2 := ereal_mean_one_neg_one_of_doubleIntegralEReal_eq (t := 1 / 3)
    (by norm_num) (hg (Lp.const 1 unitLebesgue 0)) (hg (stepIndicatorLp 1 (1 / 3)))
  exact step_eval_half_ne_third (h1.symm.trans h2)

end Papers.arxiv_2212_11200

end

end
