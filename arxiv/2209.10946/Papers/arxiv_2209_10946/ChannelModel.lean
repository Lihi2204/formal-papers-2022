module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v1),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.CorrelatedGamma
public import PaperLib.Probability.Distributions.CorrelatedNakagami
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# System Model, Cooperative HARQ-IR Protocol, and Outage Decomposition

Formalizes the wireless baseband signal and SNR model, the multivariate correlated Nakagami-$m$
and Gamma fading channel laws, and the cooperative HARQ-IR protocol outage probability decomposition
(`arXiv:2209.10946v1`).

## Main declarations

* `Papers.«arxiv-2209.10946».receivedSignal`, `Papers.«arxiv-2209.10946».instSNR`,
  `Papers.«arxiv-2209.10946».meanSNR`, `Papers.«arxiv-2209.10946».channelSNR_map_eq`: baseband
  received signal, link SNRs, and correlated Gamma SNR law.
* `Papers.«arxiv-2209.10946».coopChannelMeasure`, `Papers.«arxiv-2209.10946».accMutualInfo`,
  `Papers.«arxiv-2209.10946».relayMutualInfo`, `Papers.«arxiv-2209.10946».shiftedSNRProd`,
  `Papers.«arxiv-2209.10946».relayShiftedSNRProd`, `Papers.«arxiv-2209.10946».coopShiftedSNRProd`,
  `Papers.«arxiv-2209.10946».outageProb`, `Papers.«arxiv-2209.10946».outageProb_eq_sum`:
  cooperative HARQ-IR protocol and total-probability outage decomposition.

## Source correspondence

* `TVT_round2.tex` (`arXiv:2209.10946v1`):
  - Section II (`\label{sec_sys_mod}`), `\label{eqn_received_SD}`–`\label{eqn:joint_gamma_l}`:
    `receivedSignal`, `instSNR`, `meanSNR`, `channelAmplitudePDF_eq`, `channelPower_corr_eq`,
    `channelAmplitude_marginal_eq`, `bealieuGammaMeasure_map_mul`, `channelSNR_map_eq`,
    `channelSNR_pdf_eq`.
  - Section III (`\label{sec_out}`), `\label{eqn_out_k_be_1}`–`\label{eqn:out_rel_def_1}`:
    `coopChannelMeasure`, `accMutualInfo`, `relayMutualInfo`, `shiftedSNRProd`,
    `relayShiftedSNRProd`, `coopShiftedSNRProd`, `condOutageProb`, `broadcastProb`, `outageProb`,
    `outageProb_eq_sum`.

## Formalization notes

* None in this module (see `MomentDivergence.lean` and `README.md` `## Formalization Notes` for
  Appendix A MGF scope).
-/

public section
noncomputable section
namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators Topology

/-! ### Section 1: System and Channel Model -/

/-- Baseband received signal vector across `L` symbols in a HARQ round. -/
def receivedSignal {L : ℕ} (h P : ℝ) (x n : Fin L → ℂ) : Fin L → ℂ :=
  fun i ↦ (h * Real.sqrt P : ℝ) • x i + n i
/-- Unfolding formula for `receivedSignal`. -/
theorem receivedSignal_def {L : ℕ} (h P : ℝ) (x n : Fin L → ℂ) :
    receivedSignal h P x n = fun i ↦ (h * Real.sqrt P : ℝ) • x i + n i := (rfl)
@[simp, grind =] theorem receivedSignal_apply {L : ℕ} (h P : ℝ) (x n : Fin L → ℂ) (i : Fin L) :
    receivedSignal h P x n i = (h * Real.sqrt P : ℝ) • x i + n i := (rfl)
/-- Instantaneous received link signal-to-noise ratio `P * h ^ 2 / N₀`. -/
def instSNR (P N₀ h : ℝ) : ℝ := P * h ^ 2 / N₀
/-- Unfolding formula for `instSNR`. -/
theorem instSNR_def : instSNR = fun P N₀ h ↦ P * h ^ 2 / N₀ := (rfl)
@[simp, grind =] theorem instSNR_apply (P N₀ h : ℝ) : instSNR P N₀ h = P * h ^ 2 / N₀ := (rfl)
/-- Noiseless unit-symbol received power divided by `N₀` equals `instSNR P N₀ h` when `0 ≤ P`. -/
theorem norm_sq_receivedSignal_zero_div_eq_instSNR {L : ℕ} {h P N₀ : ℝ} (hP : 0 ≤ P)
    {x : Fin L → ℂ} {i : Fin L} (hx : ‖x i‖ = 1) :
    ‖receivedSignal h P x 0 i‖ ^ 2 / N₀ = instSNR P N₀ h := by
  rw [receivedSignal_apply, Pi.zero_apply, add_zero, norm_smul, hx, mul_one, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sq_sqrt hP, instSNR_apply, mul_comm]
/-- Coordinatewise mean received link SNR `Ω l * P l / N₀ l` across `M` HARQ rounds. -/
def meanSNR {M : ℕ} (Ω P N₀ : Fin M → ℝ) (l : Fin M) : ℝ := Ω l * P l / N₀ l
/-- Unfolding formula for `meanSNR`. -/
theorem meanSNR_def {M : ℕ} (Ω P N₀ : Fin M → ℝ) :
    meanSNR Ω P N₀ = fun l ↦ Ω l * P l / N₀ l := (rfl)
@[simp, grind =] theorem meanSNR_apply {M : ℕ} (Ω P N₀ : Fin M → ℝ) (l : Fin M) :
    meanSNR Ω P N₀ l = Ω l * P l / N₀ l := (rfl)
/-- Positivity of `meanSNR` under positive channel gains, transmit powers, and noise variances. -/
theorem meanSNR_pos {M : ℕ} {Ω P N₀ : Fin M → ℝ} (hΩ : ∀ l, 0 < Ω l) (hP : ∀ l, 0 < P l)
    (hN₀ : ∀ l, 0 < N₀ l) (l : Fin M) : 0 < meanSNR Ω P N₀ l :=
  div_pos (mul_pos (hΩ l) (hP l)) (hN₀ l)
private lemma one_sub_sq_pos_of_abs_lt_one {lam : ℝ} (hlam : |lam| < 1) : 0 < 1 - lam ^ 2 := by
  nlinarith [sq_abs lam, abs_nonneg lam]
private lemma gammaPDFReal_one_eq {m t : ℝ} (ht : 0 < t) :
    gammaPDFReal m 1 t = t ^ (m - 1) / Real.Gamma m * Real.exp (-t) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, Real.one_rpow, one_mul]; ring
private lemma div_param_eq {m Ω lam u : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) :
    u / (Ω * (1 - lam ^ 2) / m) = m * u / (Ω * (1 - lam ^ 2)) := by
  have := (one_sub_sq_pos_of_abs_lt_one hlam).ne'; field_simp [hm.ne', hΩ.ne', this]
private lemma arg_param_eq {m Ω lam t u : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hlam : |lam| < 1) :
    u * lam ^ 2 * t / (Ω * (1 - lam ^ 2) / m * (1 - lam ^ 2)) =
      m * u * lam ^ 2 * t / (Ω * (1 - lam ^ 2) ^ 2) := by
  have := (one_sub_sq_pos_of_abs_lt_one hlam).ne'; field_simp [hm.ne', hΩ.ne', this]
/-- Latent-variable integral formula for the joint correlated Nakagami-$m$ amplitude density. -/
theorem channelAmplitudePDF_eq {M : ℕ} {m : ℝ} {Ω lam x : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (hx : ∀ l, 0 < x l) :
    bealieuNakagamiDensityReal m Ω lam x =
      ∫ t in Set.Ioi 0, t ^ (m - 1) / Real.Gamma m * Real.exp (-t) *
        ∏ l, (2 * x l ^ (2 * m - 1) / (Real.Gamma m * (Ω l * (1 - lam l ^ 2) / m) ^ m) *
          Real.exp (-(m * x l ^ 2 / (Ω l * (1 - lam l ^ 2)))) *
          Real.exp (-(lam l ^ 2 * t / (1 - lam l ^ 2))) *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((m * x l ^ 2 * lam l ^ 2 * t / (Ω l * (1 - lam l ^ 2) ^ 2)) : ℝ) : ℂ)).re) := by
  rw [bealieuNakagamiDensityReal_eq_integral hm hΩ hlam hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [gammaPDFReal_one_eq ht]; congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  dsimp only; rw [div_param_eq hm (hΩ l) (hlam l), arg_param_eq hm (hΩ l) (hlam l)]
/-- Mean squared channel amplitude under `bealieuNakagamiMeasure m Ω lam` equals `Ω l`. -/
theorem channelPower_mean_eq {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (l : Fin M) :
    ∫ h : Fin M → ℝ, h l ^ 2 ∂bealieuNakagamiMeasure m Ω lam = Ω l :=
  (show HasLaw (fun h : Fin M → ℝ ↦ fun j ↦ h j ^ 2) (bealieuGammaMeasure m Ω lam)
      (bealieuNakagamiMeasure m Ω lam) from
    ⟨(measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).pow_const 2).aemeasurable,
      bealieuNakagamiMeasure_map_sq_eq m Ω lam⟩).integral_comp
    (f := fun γ : Fin M → ℝ ↦ γ l) (measurable_pi_apply l).aestronglyMeasurable |>.trans
      (integral_eval_bealieuGammaMeasure hm hΩ hlam l)
/-- Off-diagonal Pearson correlation of `h l ^ 2` and `h k ^ 2` equals `lam l ^ 2 * lam k ^ 2`. -/
theorem channelPower_corr_eq {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1) {l k : Fin M} (hlk : l ≠ k) :
    cov[fun h : Fin M → ℝ ↦ h l ^ 2, fun h ↦ h k ^ 2; bealieuNakagamiMeasure m Ω lam] /
        Real.sqrt (Var[fun h : Fin M → ℝ ↦ h l ^ 2; bealieuNakagamiMeasure m Ω lam] *
          Var[fun h : Fin M → ℝ ↦ h k ^ 2; bealieuNakagamiMeasure m Ω lam]) =
      lam l ^ 2 * lam k ^ 2 := by
  have hms : Measurable (fun h : Fin M → ℝ ↦ fun j ↦ h j ^ 2) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).pow_const 2
  have hcov := covariance_map (μ := bealieuNakagamiMeasure m Ω lam)
    (measurable_pi_apply l).aestronglyMeasurable (measurable_pi_apply k).aestronglyMeasurable
    hms.aemeasurable
  have hv (j : Fin M) := variance_map (μ := bealieuNakagamiMeasure m Ω lam)
    (measurable_pi_apply j).aemeasurable hms.aemeasurable
  rw [bealieuNakagamiMeasure_map_sq_eq] at hcov hv
  have hres := bealieuGammaMeasure_corr_eq hm hΩ hlam hlk
  rw [hcov, hv l, hv k] at hres; simpa only [Function.comp_def] using hres
/-- Whenever `|lam j| < 1`, the squared-amplitude cross-correlation is strictly less than `1`. -/
theorem channelPower_corr_lt_one {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ j, |lam j| < 1)
    (l k : Fin M) : lam l ^ 2 * lam k ^ 2 < 1 := by
  have hb (j : Fin M) : lam j ^ 2 < 1 := by nlinarith [sq_abs (lam j), hlam j, abs_nonneg (lam j)]
  nlinarith [hb l, hb k, sq_nonneg (lam l), sq_nonneg (lam k)]
/-- Fast-fading (`lam = 0`) yields independent Nakagami-$m$ rounds and zero power correlation. -/
theorem channelPower_corr_zero_lam {M : ℕ} {m : ℝ} {Ω : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) {l k : Fin M} (hlk : l ≠ k) :
    bealieuNakagamiMeasure m Ω 0 =
        (Measure.pi fun j ↦ TauCeti.Probability.nakagamiMeasure m (Ω j)) ∧
      cov[fun h : Fin M → ℝ ↦ h l ^ 2, fun h ↦ h k ^ 2; bealieuNakagamiMeasure m Ω 0] /
        Real.sqrt (Var[fun h : Fin M → ℝ ↦ h l ^ 2; bealieuNakagamiMeasure m Ω 0] *
          Var[fun h : Fin M → ℝ ↦ h k ^ 2; bealieuNakagamiMeasure m Ω 0]) = 0 :=
  ⟨bealieuNakagamiMeasure_zero_lam hm hΩ,
    by rw [channelPower_corr_eq hm hΩ (fun _ ↦ by norm_num) hlk]; simp⟩
/-- Marginal law of each channel amplitude `h l` under `bealieuNakagamiMeasure m Ω lam`. -/
theorem channelAmplitude_marginal_eq {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1) (l : Fin M) :
    (bealieuNakagamiMeasure m Ω lam).map (Function.eval l) =
      TauCeti.Probability.nakagamiMeasure m (Ω l) := bealieuNakagamiMeasure_map_eval hm hΩ hlam l
/-- Explicit Nakagami-$m$ PDF formula on `(0, ∞)` for the marginal channel amplitude `h l`. -/
theorem channelAmplitude_marginal_pdf_eq {M : ℕ} {m : ℝ} {Ω : Fin M → ℝ} {l : Fin M} {x : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω l) (hx : 0 < x) : TauCeti.Probability.nakagamiPDFReal m (Ω l) x =
    2 * m ^ m * x ^ (2 * m - 1) / ((Ω l) ^ m * Real.Gamma m) * Real.exp (-(m / Ω l * x ^ 2)) := by
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hx, Real.div_rpow hm.le hΩ.le]
  field_simp [(Real.rpow_pos_of_pos hΩ m).ne', (Real.Gamma_pos_of_pos hm).ne']
private lemma bealieuGammaMixPDFReal_mul {m Ω lam t y c : ℝ} (hc : 0 < c) :
    c⁻¹ * bealieuGammaMixPDFReal m Ω lam t (c⁻¹ * y) =
      bealieuGammaMixPDFReal m (c * Ω) lam t y := by
  have hci := inv_pos.mpr hc; rw [bealieuGammaMixPDFReal_def, bealieuGammaMixPDFReal_def]
  by_cases h : 0 < m ∧ 0 < c * Ω ∧ |lam| < 1 ∧ 0 ≤ t ∧ 0 ≤ y
  · obtain ⟨hm, hcΩ, hlam, ht, hy⟩ := h; have hΩ := pos_of_mul_pos_right hcΩ hc.le
    have h1 := one_sub_sq_pos_of_abs_lt_one hlam
    set a := Ω * (1 - lam ^ 2) / m; have ha : 0 < a := div_pos (mul_pos hΩ h1) hm
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hm, hΩ, hlam, ht, mul_nonneg hci.le hy⟩ hn),
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hm, hcΩ, hlam, ht, hy⟩ hn]
    dsimp only; rw [show c * Ω * (1 - lam ^ 2) / m = c * a by simp only [a]; ring,
      show c⁻¹ * y / a = y / (c * a) by field_simp [hc.ne', ha.ne'],
      show c⁻¹ * y * lam ^ 2 * t / (a * (1 - lam ^ 2)) =
        y * lam ^ 2 * t / (c * a * (1 - lam ^ 2)) by field_simp [hc.ne', ha.ne', h1.ne']]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp only [mul_zero]; by_cases hm1 : m = 1
      · subst hm1; simp [Real.rpow_one]; field_simp [hc.ne', ha.ne']
      · rw [Real.zero_rpow (sub_ne_zero.mpr hm1)]; simp
    · simp only [← mul_assoc]; congr 3
      rw [Real.mul_rpow hci.le hy_pos.le, Real.mul_rpow hc.le ha.le, Real.inv_rpow hc.le]
      have h' : c * c ^ (m - 1) = c ^ m := by simpa using (Real.rpow_add hc 1 (m - 1)).symm
      field_simp [(Real.Gamma_pos_of_pos hm).ne', (Real.rpow_pos_of_pos hc m).ne',
        (Real.rpow_pos_of_pos ha m).ne', hc.ne']; exact h'.symm
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd ⟨hp.1, mul_pos hc hp.2.1, hp.2.2.1, hp.2.2.2.1,
      nonneg_of_mul_nonneg_right hp.2.2.2.2 hci⟩ h), ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
      mul_zero]
private lemma bealieuGammaMixMeasure_map_mul (m Ω lam t : ℝ) {c : ℝ} (hc : 0 < c) :
    (bealieuGammaMixMeasure m Ω lam t).map (fun x : ℝ ↦ c * x) =
      bealieuGammaMixMeasure m (c * Ω) lam t := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hvol : (volume : Measure ℝ).map e = ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    change (volume : Measure ℝ).map (c * ·) = _
    rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
  rw [bealieuGammaMixMeasure_def, bealieuGammaMixMeasure_def, show (fun x : ℝ ↦ c * x) = e from rfl,
    MeasurableEquiv.map_withDensity e volume _, hvol, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, show e.symm y = c⁻¹ * y from rfl,
    ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, bealieuGammaMixPDFReal_mul hc]
/-- Coordinatewise positive scaling of `bealieuGammaMeasure m Ω lam` scales `Ω` coordinatewise. -/
theorem bealieuGammaMeasure_map_mul {n : ℕ} {m : ℝ} {Ω lam c : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (hc : ∀ l, 0 < c l) :
    (bealieuGammaMeasure m Ω lam).map (fun x l ↦ c l * x l) =
      bealieuGammaMeasure m (fun l ↦ c l * Ω l) lam := by
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam, bealieuGammaMeasure_eq_bind hm
      (fun l ↦ mul_pos (hc l) (hΩ l)) hlam, Measure.map_bind (g := fun x : Fin n → ℝ ↦
      fun l ↦ c l * x l) (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable
      (measurable_pi_iff.mpr fun l ↦ measurable_const.mul (measurable_pi_apply l)).aemeasurable]
  refine Measure.bind_congr_right ((TauCeti.Probability.ae_pos_gammaMeasure m 1).mono fun t _ ↦ ?_)
  have _ (l : Fin n) : SigmaFinite ((bealieuGammaMixMeasure m (Ω l) (lam l) t).map (c l * ·)) := by
    rw [bealieuGammaMixMeasure_map_mul m (Ω l) (lam l) t (hc l)]; infer_instance
  dsimp only; rw [Measure.pi_map_pi (f := fun l x ↦ c l * x)
    fun l ↦ (measurable_const.mul measurable_id).aemeasurable]
  congr 1; funext l; exact bealieuGammaMixMeasure_map_mul m (Ω l) (lam l) t (hc l)
/-- Selection along `e : Fin K ↪ Fin M` maps `bealieuGammaMeasure` to `Ω ∘ e, lam ∘ e`. -/
theorem bealieuGammaMeasure_map_precomp {M K : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (e : Fin K ↪ Fin M) :
    (bealieuGammaMeasure m Ω lam).map (fun γ : Fin M → ℝ ↦ γ ∘ e) =
      bealieuGammaMeasure m (Ω ∘ e) (lam ∘ e) := by
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam, bealieuGammaMeasure_eq_bind (Ω := Ω ∘ e)
      (lam := lam ∘ e) hm (fun i ↦ hΩ (e i)) (fun i ↦ hlam (e i)), Measure.map_bind
      (g := fun γ : Fin M → ℝ ↦ γ ∘ e) (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)).aemeasurable]
  refine Measure.bind_congr_right ((TauCeti.Probability.ae_pos_gammaMeasure m 1).mono fun t ht ↦ ?_)
  have _ (l : Fin M) := isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le
  exact (TauCeti.measurePreserving_pi_comp_embedding
    (fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) e).map_eq
/-- Restricting `bealieuGammaMeasure` to the first `K` coordinates restricts `Ω` and `lam`. -/
theorem bealieuGammaMeasure_map_castLE {M K : ℕ} (hKM : K ≤ M) {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    (bealieuGammaMeasure m Ω lam).map (fun γ (i : Fin K) ↦ γ (Fin.castLE hKM i)) =
      bealieuGammaMeasure m (fun i ↦ Ω (Fin.castLE hKM i)) (fun i ↦ lam (Fin.castLE hKM i)) :=
  bealieuGammaMeasure_map_precomp hm hΩ hlam (Fin.castLEEmb hKM)
/-- Pushing forward `bealieuNakagamiMeasure` under `instSNR` yields `bealieuGammaMeasure`. -/
theorem channelSNR_map_eq {M : ℕ} {m : ℝ} {Ω lam P N₀ : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    (hP : ∀ l, 0 < P l) (hN₀ : ∀ l, 0 < N₀ l) :
    (bealieuNakagamiMeasure m Ω lam).map (fun h l ↦ instSNR (P l) (N₀ l) (h l)) =
      bealieuGammaMeasure m (meanSNR Ω P N₀) lam := by
  rw [show (fun h : Fin M → ℝ ↦ fun l ↦ instSNR (P l) (N₀ l) (h l)) =
      (fun x : Fin M → ℝ ↦ fun l ↦ (P l / N₀ l) * x l) ∘ (fun h l ↦ h l ^ 2) by
      ext h l; simp [instSNR_apply]; ring,
    ← Measure.map_map (g := fun x : Fin M → ℝ ↦ fun l ↦ (P l / N₀ l) * x l)
      (f := fun h : Fin M → ℝ ↦ fun l ↦ h l ^ 2)
      (measurable_pi_iff.mpr fun l ↦ measurable_const.mul (measurable_pi_apply l))
      (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply l).pow_const 2),
    bealieuNakagamiMeasure_map_sq_eq, bealieuGammaMeasure_map_mul hm hΩ hlam
      (fun l ↦ div_pos (hP l) (hN₀ l))]
  congr 1; ext l; rw [meanSNR_apply]; ring
/-- Marginal Gamma distribution of the received SNR in round `l`. -/
theorem channelSNR_marginal_eq {M : ℕ} {m : ℝ} {Ω lam P N₀ : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1)
    (hP : ∀ j, 0 < P j) (hN₀ : ∀ j, 0 < N₀ j) (l : Fin M) :
    (bealieuGammaMeasure m (meanSNR Ω P N₀) lam).map (Function.eval l) =
      gammaMeasure m (m / meanSNR Ω P N₀ l) :=
  bealieuGammaMeasure_map_eval hm (meanSNR_pos hΩ hP hN₀) hlam l
/-- Latent-variable integral representation of the joint received SNR density. -/
theorem channelSNR_pdf_eq {M : ℕ} {m : ℝ} {Ω lam P N₀ γ : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    (hP : ∀ l, 0 < P l) (hN₀ : ∀ l, 0 < N₀ l) (hγ : ∀ l, 0 ≤ γ l) :
    bealieuGammaDensityReal m (meanSNR Ω P N₀) lam γ =
      ∫ t in Set.Ioi 0, t ^ (m - 1) / Real.Gamma m * Real.exp (-t) *
        ∏ l, (γ l ^ (m - 1) / (Real.Gamma m * (meanSNR Ω P N₀ l * (1 - lam l ^ 2) / m) ^ m) *
          Real.exp (-(m * γ l / (meanSNR Ω P N₀ l * (1 - lam l ^ 2)))) *
          Real.exp (-(lam l ^ 2 * t / (1 - lam l ^ 2))) *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((m * γ l * lam l ^ 2 * t /
              (meanSNR Ω P N₀ l * (1 - lam l ^ 2) ^ 2)) : ℝ) : ℂ)).re) := by
  have hΩ' := meanSNR_pos hΩ hP hN₀; rw [bealieuGammaDensityReal_of_valid hm hΩ' hlam γ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [gammaPDFReal_one_eq ht]; congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [bealieuGammaMixPDFReal_of_pos hm (hΩ' l) (hlam l) ht.le (hγ l)]; dsimp only
  rw [div_param_eq hm (hΩ' l) (hlam l), arg_param_eq hm (hΩ' l) (hlam l)]

/-! ### Section 2: Cooperative HARQ-IR Protocol and Outage Probability -/

/-- Joint probability law of the three independent link SNR vectors `(γ_SD, γ_SR, γ_RD)`. -/
def coopChannelMeasure {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) :
    Measure ((Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :=
  (bealieuGammaMeasure m Ω_SD lam_SD).prod
    ((bealieuGammaMeasure m Ω_SR lam_SR).prod (bealieuGammaMeasure m Ω_RD lam_RD))
/-- Unfolding formula for `coopChannelMeasure`. -/
theorem coopChannelMeasure_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) :
    coopChannelMeasure m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD =
      (bealieuGammaMeasure m Ω_SD lam_SD).prod
        ((bealieuGammaMeasure m Ω_SR lam_SR).prod (bealieuGammaMeasure m Ω_RD lam_RD)) := (rfl)
/-- `coopChannelMeasure` is always a finite measure. -/
instance isFiniteMeasure_coopChannelMeasure {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) :
    IsFiniteMeasure (coopChannelMeasure m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD) := by
  rw [coopChannelMeasure_def]; infer_instance
/-- Under valid parameters on all three links, `coopChannelMeasure` is a probability measure. -/
theorem isProbabilityMeasure_coopChannelMeasure {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ} (hm : 0 < m)
    (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    IsProbabilityMeasure (coopChannelMeasure m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SD hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SR hlam_SR
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  rw [coopChannelMeasure_def]; infer_instance
private def finFilterLt (M K : ℕ) : Finset (Fin M) := Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K
private def finFilterIco (M r K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K
/-- Accumulated mutual information at the destination after `K` rounds with `r` broadcast rounds. -/
@[expose] def accMutualInfo {M : ℕ} (K r : ℕ) (γ_SD γ_RD : Fin M → ℝ) : ℝ :=
  (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), Real.logb 2 (1 + γ_SD l)) +
    (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K),
      Real.logb 2 (1 + γ_RD l))
/-- Unfolding formula for `accMutualInfo`. -/
theorem accMutualInfo_def {M : ℕ} (K r : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    accMutualInfo K r γ_SD γ_RD = (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r),
      Real.logb 2 (1 + γ_SD l)) + (∑ l ∈ Finset.univ.filter
        (fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K), Real.logb 2 (1 + γ_RD l)) := (rfl)
/-- Accumulated mutual information after `0` rounds is `0`. -/
theorem accMutualInfo_zero_zero {M : ℕ} (γ_SD γ_RD : Fin M → ℝ) :
    accMutualInfo 0 0 γ_SD γ_RD = 0 := by simp [accMutualInfo_def]
/-- Accumulated mutual information per symbol at the relay after `r` broadcasting rounds. -/
@[expose] def relayMutualInfo {M : ℕ} (r : ℕ) (γ_SR : Fin M → ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), Real.logb 2 (1 + γ_SR l)
/-- Unfolding formula for `relayMutualInfo`. -/
theorem relayMutualInfo_def {M : ℕ} (r : ℕ) (γ_SR : Fin M → ℝ) : relayMutualInfo r γ_SR =
    ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), Real.logb 2 (1 + γ_SR l) := (rfl)
@[simp, grind =] theorem relayMutualInfo_zero {M : ℕ} (γ_SR : Fin M → ℝ) :
    relayMutualInfo 0 γ_SR = 0 := by simp [relayMutualInfo_def]
@[simp, grind =] theorem accMutualInfo_self {M : ℕ} (K : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    accMutualInfo K K γ_SD γ_RD = relayMutualInfo K γ_SD := by
  rw [accMutualInfo_def, relayMutualInfo_def, Finset.filter_eq_empty_iff
    (p := fun l : Fin M ↦ K ≤ (l : ℕ) ∧ (l : ℕ) < K) |>.mpr fun _ _ h ↦
    lt_irrefl K (lt_of_le_of_lt h.1 h.2), Finset.sum_empty, add_zero]
/-- Product of shifted link SNRs over the first `K` HARQ rounds (`Y_K^D`). -/
@[expose] def shiftedSNRProd {M : ℕ} (K : ℕ) (γ : Fin M → ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K), (1 + γ l)
/-- Unfolding formula for `shiftedSNRProd`. -/
theorem shiftedSNRProd_def {M : ℕ} (K : ℕ) (γ : Fin M → ℝ) :
    shiftedSNRProd K γ = ∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K), (1 + γ l) := (rfl)
@[simp, grind =] theorem shiftedSNRProd_zero {M : ℕ} (γ : Fin M → ℝ) :
    shiftedSNRProd 0 γ = 1 := by simp [shiftedSNRProd_def]
/-- `shiftedSNRProd K` is continuous on `Fin M → ℝ`. -/
@[fun_prop] theorem continuous_shiftedSNRProd {M : ℕ} (K : ℕ) :
    Continuous (shiftedSNRProd K : (Fin M → ℝ) → ℝ) := by
  change Continuous (fun γ : Fin M → ℝ ↦ ∏ l ∈ finFilterLt M K, (1 + γ l)); fun_prop
/-- `shiftedSNRProd K` is Borel measurable on `Fin M → ℝ`. -/
@[fun_prop] theorem measurable_shiftedSNRProd {M : ℕ} (K : ℕ) :
    Measurable (shiftedSNRProd K : (Fin M → ℝ) → ℝ) := (continuous_shiftedSNRProd K).measurable
/-- Product of shifted source-to-relay SNRs (`Y_r^R`), with `Y_0^R = 0`. -/
@[expose] def relayShiftedSNRProd {M : ℕ} (r : ℕ) (γ_SR : Fin M → ℝ) : ℝ :=
  if r = 0 then 0 else ∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), (1 + γ_SR l)
/-- Unfolding formula for `relayShiftedSNRProd`. -/
theorem relayShiftedSNRProd_def {M : ℕ} (r : ℕ) (γ_SR : Fin M → ℝ) : relayShiftedSNRProd r γ_SR =
    if r = 0 then 0 else ∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), (1 + γ_SR l) :=
  (rfl)
@[simp, grind =] theorem relayShiftedSNRProd_zero {M : ℕ} (γ_SR : Fin M → ℝ) :
    relayShiftedSNRProd 0 γ_SR = 0 := by simp [relayShiftedSNRProd_def]
@[simp, grind =] theorem relayShiftedSNRProd_succ {M : ℕ} (r : ℕ) (γ_SR : Fin M → ℝ) :
    relayShiftedSNRProd (r + 1) γ_SR = shiftedSNRProd (r + 1) γ_SR := by
  simp [relayShiftedSNRProd_def, shiftedSNRProd_def]
/-- For positive `r`, `relayShiftedSNRProd r` coincides with `shiftedSNRProd r`. -/
theorem relayShiftedSNRProd_of_pos {M : ℕ} {r : ℕ} (hr : 0 < r) (γ_SR : Fin M → ℝ) :
    relayShiftedSNRProd r γ_SR = shiftedSNRProd r γ_SR := by
  rw [relayShiftedSNRProd_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne', shiftedSNRProd_def]
/-- `relayShiftedSNRProd r` is Borel measurable on `Fin M → ℝ`. -/
@[fun_prop] theorem measurable_relayShiftedSNRProd {M : ℕ} (r : ℕ) :
    Measurable (relayShiftedSNRProd r : (Fin M → ℝ) → ℝ) := by
  cases r with
  | zero => rw [show (relayShiftedSNRProd 0 : (Fin M → ℝ) → ℝ) = fun _ ↦ 0 from
      funext relayShiftedSNRProd_zero]; exact measurable_const
  | succ k => rw [show (relayShiftedSNRProd (k + 1) : (Fin M → ℝ) → ℝ) = shiftedSNRProd (k + 1)
      from funext (relayShiftedSNRProd_succ k)]; exact measurable_shiftedSNRProd (k + 1)
/-- Cooperative shifted-SNR product `Y_{K,r}^D` combining `SD` (`< r`) and `RD` (`r ≤ · < K`). -/
@[expose] def coopShiftedSNRProd {M : ℕ} (K r : ℕ) (γ_SD γ_RD : Fin M → ℝ) : ℝ :=
  (∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), (1 + γ_SD l)) *
    (∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K), (1 + γ_RD l))
/-- Unfolding formula for `coopShiftedSNRProd`. -/
theorem coopShiftedSNRProd_def {M : ℕ} (K r : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopShiftedSNRProd K r γ_SD γ_RD =
      (∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), (1 + γ_SD l)) *
        (∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K), (1 + γ_RD l)) :=
  (rfl)
@[simp, grind =] theorem coopShiftedSNRProd_self {M : ℕ} (K : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopShiftedSNRProd K K γ_SD γ_RD = shiftedSNRProd K γ_SD := by
  rw [coopShiftedSNRProd_def, shiftedSNRProd_def, Finset.filter_eq_empty_iff
    (p := fun l : Fin M ↦ K ≤ (l : ℕ) ∧ (l : ℕ) < K) |>.mpr fun _ _ h ↦
    lt_irrefl K (lt_of_le_of_lt h.1 h.2), Finset.prod_empty, mul_one]
@[simp, grind =] theorem coopShiftedSNRProd_zero_right {M : ℕ} (K : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopShiftedSNRProd K 0 γ_SD γ_RD = shiftedSNRProd K γ_RD := by
  simp [coopShiftedSNRProd_def, shiftedSNRProd_def]
/-- Factorization of `coopShiftedSNRProd K r` into `shiftedSNRProd r γ_SD` and the `RD` part. -/
theorem coopShiftedSNRProd_eq_mul_prod {M : ℕ} (K r : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopShiftedSNRProd K r γ_SD γ_RD = shiftedSNRProd r γ_SD *
      ∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K), (1 + γ_RD l) := (rfl)
/-- `coopShiftedSNRProd K r` is jointly continuous on `(Fin M → ℝ) × (Fin M → ℝ)`. -/
@[fun_prop] theorem continuous_coopShiftedSNRProd {M : ℕ} (K r : ℕ) :
    Continuous (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ coopShiftedSNRProd K r p.1 p.2) := by
  simp_rw [coopShiftedSNRProd_def]; fun_prop
/-- `coopShiftedSNRProd K r` is jointly Borel measurable on `(Fin M → ℝ) × (Fin M → ℝ)`. -/
@[fun_prop] theorem measurable_coopShiftedSNRProd {M : ℕ} (K r : ℕ) :
    Measurable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ coopShiftedSNRProd K r p.1 p.2) :=
  (continuous_coopShiftedSNRProd K r).measurable
/-- Event `BC = r` on `γ_SR` that `r` of `K` rounds take place in the broadcasting phase. -/
def broadcastEvent {M : ℕ} (K r : ℕ) (R : ℝ) : Set (Fin M → ℝ) :=
  if r < K then {γ_SR | relayMutualInfo (r - 1) γ_SR < R ∧ R ≤ relayMutualInfo r γ_SR}
  else {γ_SR | relayMutualInfo (K - 1) γ_SR < R}
/-- Unfolding formula for `broadcastEvent`. -/
theorem broadcastEvent_def {M : ℕ} (K r : ℕ) (R : ℝ) : broadcastEvent (M := M) K r R =
    if r < K then {γ_SR | relayMutualInfo (r - 1) γ_SR < R ∧ R ≤ relayMutualInfo r γ_SR}
    else {γ_SR | relayMutualInfo (K - 1) γ_SR < R} := (rfl)
@[simp, grind =] theorem mem_broadcastEvent_iff {M : ℕ} {K r : ℕ} {R : ℝ} {γ_SR : Fin M → ℝ} :
    γ_SR ∈ broadcastEvent K r R ↔ if r < K then
      relayMutualInfo (r - 1) γ_SR < R ∧ R ≤ relayMutualInfo r γ_SR
      else relayMutualInfo (K - 1) γ_SR < R := by rw [broadcastEvent_def]; split_ifs <;> rfl
/-- Cooperative HARQ-IR outage event at the destination after `K` rounds at rate `R`. -/
def coopOutageEvent {M : ℕ} (K : ℕ) (R : ℝ) : Set ((Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :=
  ⋃ r ∈ Finset.Icc 1 K, {ω | ω.2.1 ∈ broadcastEvent K r R ∧ accMutualInfo K r ω.1 ω.2.2 ≤ R}
/-- Unfolding formula for `coopOutageEvent`. -/
theorem coopOutageEvent_def {M : ℕ} (K : ℕ) (R : ℝ) : coopOutageEvent (M := M) K R =
    ⋃ r ∈ Finset.Icc 1 K, {ω | ω.2.1 ∈ broadcastEvent K r R ∧ accMutualInfo K r ω.1 ω.2.2 ≤ R} :=
  (rfl)
@[simp, grind =] theorem mem_coopOutageEvent_iff {M : ℕ} {K : ℕ} {R : ℝ}
    {ω : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)} : ω ∈ coopOutageEvent K R ↔
    ∃ r ∈ Finset.Icc 1 K, ω.2.1 ∈ broadcastEvent K r R ∧ accMutualInfo K r ω.1 ω.2.2 ≤ R := by
  rw [coopOutageEvent_def, Set.mem_iUnion₂]; simp only [Set.mem_ofPred_eq, exists_prop]
/-- Conditional outage probability `P_out(K | BC = r)` at the destination. -/
def condOutageProb {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (K r : ℕ) (R : ℝ) : ℝ :=
  ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).real
    {p | accMutualInfo K r p.1 p.2 ≤ R}
/-- Unfolding formula for `condOutageProb`. -/
theorem condOutageProb_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (K r : ℕ)
    (R : ℝ) : condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R =
    ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).real
      {p | accMutualInfo K r p.1 p.2 ≤ R} := (rfl)
/-- Probability `Pr(BC = r)` that `r` of `K` rounds occur in the broadcasting phase. -/
def broadcastProb {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ) (K r : ℕ) (R : ℝ) : ℝ :=
  (bealieuGammaMeasure m Ω_SR lam_SR).real (broadcastEvent K r R)
/-- Unfolding formula for `broadcastProb`. -/
theorem broadcastProb_def {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ) (K r : ℕ) (R : ℝ) :
    broadcastProb m Ω_SR lam_SR K r R =
      (bealieuGammaMeasure m Ω_SR lam_SR).real (broadcastEvent K r R) := (rfl)
/-- Overall cooperative HARQ-IR outage probability `P_out(K)` after `K` rounds at rate `R`. -/
def outageProb {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (K : ℕ) (R : ℝ) : ℝ :=
  (coopChannelMeasure m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD).real (coopOutageEvent K R)
/-- Unfolding formula for `outageProb`. -/
theorem outageProb_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (K : ℕ) (R : ℝ) : outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K R =
    (coopChannelMeasure m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD).real (coopOutageEvent K R) := (rfl)
/-- `condOutageProb` is always nonnegative. -/
theorem condOutageProb_nonneg {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    (K r : ℕ) (R : ℝ) : 0 ≤ condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R := measureReal_nonneg
/-- `broadcastProb` is always nonnegative. -/
theorem broadcastProb_nonneg {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ)
    (K r : ℕ) (R : ℝ) : 0 ≤ broadcastProb m Ω_SR lam_SR K r R := measureReal_nonneg
/-- `outageProb` is always nonnegative. -/
theorem outageProb_nonneg {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (K : ℕ) (R : ℝ) : 0 ≤ outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K R := measureReal_nonneg
private lemma bealieuGammaMeasure_univ_le_one {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) :
    bealieuGammaMeasure m Ω lam Set.univ ≤ 1 := by
  by_cases hv : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · have _ := isProbabilityMeasure_bealieuGammaMeasure hv.1 hv.2.1 hv.2.2; simp
  · rw [bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv]; simp
private lemma measureReal_le_one_of_univ_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : μ Set.univ ≤ 1) (s : Set α) : μ.real s ≤ 1 := by
  rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ s)).trans h)
/-- `condOutageProb` is at most `1`. -/
theorem condOutageProb_le_one {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    (K r : ℕ) (R : ℝ) : condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R ≤ 1 := by
  refine measureReal_le_one_of_univ_le_one ?_ _; rw [← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' (bealieuGammaMeasure_univ_le_one _ _ _) (bealieuGammaMeasure_univ_le_one _ _ _)
/-- `broadcastProb` is at most `1`. -/
theorem broadcastProb_le_one {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ)
    (K r : ℕ) (R : ℝ) : broadcastProb m Ω_SR lam_SR K r R ≤ 1 :=
  measureReal_le_one_of_univ_le_one (bealieuGammaMeasure_univ_le_one m Ω_SR lam_SR) _
/-- `outageProb` is at most `1`. -/
theorem outageProb_le_one {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (K : ℕ) (R : ℝ) : outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K R ≤ 1 := by
  refine measureReal_le_one_of_univ_le_one ?_ _; rw [coopChannelMeasure_def, ← Set.univ_prod_univ,
    Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' (bealieuGammaMeasure_univ_le_one _ _ _) (mul_le_one'
    (bealieuGammaMeasure_univ_le_one _ _ _) (bealieuGammaMeasure_univ_le_one _ _ _))
private lemma measurable_relayMutualInfo {M : ℕ} (r : ℕ) :
    Measurable (relayMutualInfo r : (Fin M → ℝ) → ℝ) := by
  simp_rw [show (relayMutualInfo r : (Fin M → ℝ) → ℝ) = fun γ ↦ _ from
    funext (relayMutualInfo_def r), Real.logb]
  exact Finset.measurable_sum _ fun l _ ↦
    (Real.measurable_log.comp (measurable_const.add (measurable_pi_apply l))).div_const _
private lemma measurable_accMutualInfo {M : ℕ} (K r : ℕ) :
    Measurable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ accMutualInfo K r p.1 p.2) := by
  simp_rw [accMutualInfo_def, Real.logb]
  exact (Finset.measurable_sum _ fun l _ ↦ (Real.measurable_log.comp
      (measurable_const.add ((measurable_pi_apply l).comp measurable_fst))).div_const _).add
    (Finset.measurable_sum _ fun l _ ↦ (Real.measurable_log.comp
      (measurable_const.add ((measurable_pi_apply l).comp measurable_snd))).div_const _)
/-- `broadcastEvent K r R` is Borel measurable. -/
theorem measurableSet_broadcastEvent {M : ℕ} (K r : ℕ) (R : ℝ) :
    MeasurableSet (broadcastEvent (M := M) K r R) := by
  rw [broadcastEvent_def]; split_ifs
  · exact (measurableSet_lt (measurable_relayMutualInfo _) measurable_const).inter
      (measurableSet_le measurable_const (measurable_relayMutualInfo _))
  · exact measurableSet_lt (measurable_relayMutualInfo _) measurable_const
private lemma measurableSet_outageSlice {M : ℕ} (K r : ℕ) (R : ℝ) :
    MeasurableSet {ω : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) |
      ω.2.1 ∈ broadcastEvent K r R ∧ accMutualInfo K r ω.1 ω.2.2 ≤ R} :=
  ((measurableSet_broadcastEvent K r R).preimage (measurable_fst.comp measurable_snd)).inter
    (measurableSet_le ((measurable_accMutualInfo K r).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) measurable_const)
/-- `coopOutageEvent K R` is Borel measurable. -/
theorem measurableSet_coopOutageEvent {M : ℕ} (K : ℕ) (R : ℝ) :
    MeasurableSet (coopOutageEvent (M := M) K R) := by
  rw [coopOutageEvent_def]; exact Finset.measurableSet_biUnion _ fun r _ ↦
    measurableSet_outageSlice K r R
private lemma relayMutualInfo_mono_of_nonneg {M : ℕ} {γ : Fin M → ℝ} (hγ : ∀ l, 0 ≤ γ l) :
    Monotone (fun r ↦ relayMutualInfo r γ) := fun _ _ hab ↦ by
  dsimp only; rw [relayMutualInfo_def, relayMutualInfo_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
    simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, by omega⟩)
    fun l _ _ ↦ Real.logb_nonneg one_lt_two (by linarith [hγ l])
/-- On `{γ | ∀ l, 0 ≤ γ l}`, the events `broadcastEvent K r R` (`1 ≤ r ≤ K`) are disjoint. -/
theorem disjoint_broadcastEvent_of_nonneg {M : ℕ} {K r₁ r₂ : ℕ} {R : ℝ}
    (hr₁ : r₁ ∈ Finset.Icc 1 K) (hr₂ : r₂ ∈ Finset.Icc 1 K) (hne : r₁ ≠ r₂)
    {γ_SR : Fin M → ℝ} (hγ : ∀ l, 0 ≤ γ_SR l) :
    ¬ (γ_SR ∈ broadcastEvent K r₁ R ∧ γ_SR ∈ broadcastEvent K r₂ R) := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact fun ⟨h1, h2⟩ ↦ this hr₂ hr₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm) ⟨h2, h1⟩
  rintro ⟨h1, h2⟩; rw [Finset.mem_Icc] at hr₁ hr₂
  rw [mem_broadcastEvent_iff, ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hlt hr₂.2) h]
    at h1
  have hle := relayMutualInfo_mono_of_nonneg hγ (show r₁ ≤ r₂ - 1 by omega)
  rw [mem_broadcastEvent_iff] at h2; split_ifs at h2 with hr₂K
  · linarith [h1.2, h2.1]
  · obtain rfl : r₂ = K := by omega
    linarith [h1.2, h2]
/-- Every `γ_SR` belongs to `⋃ r ∈ {1, …, K}, broadcastEvent K r R` when `1 ≤ K` and `0 < R`. -/
theorem mem_biUnion_broadcastEvent {M : ℕ} {K : ℕ} {R : ℝ} (hK : 1 ≤ K) (hR : 0 < R)
    (γ_SR : Fin M → ℝ) : γ_SR ∈ ⋃ r ∈ Finset.Icc 1 K, broadcastEvent K r R := by
  rw [Set.mem_iUnion₂]; by_cases hlast : relayMutualInfo (K - 1) γ_SR < R
  · exact ⟨K, Finset.mem_Icc.mpr ⟨hK, le_rfl⟩, by
      rw [mem_broadcastEvent_iff, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl K)]; exact hlast⟩
  · push Not at hlast; have hK2 : 1 < K := by
      by_contra hK1; obtain rfl : K = 1 := by omega
      simp only [tsub_self, relayMutualInfo_zero] at hlast; linarith
    let S := (Finset.Icc 1 (K - 1)).filter fun r ↦ R ≤ relayMutualInfo r γ_SR
    obtain ⟨hrI, hrge⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨K - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hlast⟩⟩)
    rw [Finset.mem_Icc] at hrI; refine ⟨S.min' _, Finset.mem_Icc.mpr ⟨hrI.1, by omega⟩, ?_⟩
    rw [mem_broadcastEvent_iff, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; refine ⟨?_, hrge⟩
    rcases eq_or_lt_of_le hrI.1 with hr1 | hr1
    · rw [← hr1, tsub_self, relayMutualInfo_zero]; exact hR
    · by_contra hge; push Not at hge; exact absurd (Finset.min'_le S (S.min' _ - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)) (by omega)
/-- For `1 ≤ K` and `0 < R`, `broadcastProb` sums to `1` over `r ∈ {1, …, K}`. -/
theorem sum_broadcastProb_eq_one {M : ℕ} {m : ℝ} {Ω_SR lam_SR : Fin M → ℝ} {K : ℕ} {R : ℝ}
    (hK : 1 ≤ K) (hR : 0 < R) (hm : 0 < m) (hΩ_SR : ∀ l, 0 < Ω_SR l)
    (hlam_SR : ∀ l, |lam_SR l| < 1) :
    ∑ r ∈ Finset.Icc 1 K, broadcastProb m Ω_SR lam_SR K r R = 1 := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SR hlam_SR
  simp_rw [broadcastProb_def]; rw [← measureReal_biUnion_finset₀ (fun _ hr₁ _ hr₂ hne ↦
      measure_mono_null (t := {γ : Fin M → ℝ | ¬ ∀ l, 0 < γ l}) (fun _ h hp ↦
        disjoint_broadcastEvent_of_nonneg hr₁ hr₂ hne (fun l ↦ (hp l).le) h)
      (ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω_SR lam_SR)))
    (fun r _ ↦ (measurableSet_broadcastEvent K r R).nullMeasurableSet), Set.eq_univ_of_forall
      (mem_biUnion_broadcastEvent hK hR), MeasureTheory.measureReal_def, measure_univ,
    ENNReal.toReal_one]
/-- **Total Probability Theorem for Cooperative HARQ-IR**: `outageProb` decomposes over `BC = r`. -/
theorem outageProb_eq_sum {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (K : ℕ) (R : ℝ) : outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K R =
    ∑ r ∈ Finset.Icc 1 K,
      condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R * broadcastProb m Ω_SR lam_SR K r R := by
  let P := coopChannelMeasure m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD
  let A (r : ℕ) : Set ((Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :=
    {ω | ω.2.1 ∈ broadcastEvent K r R ∧ accMutualInfo K r ω.1 ω.2.2 ≤ R}
  have hnull : P {ω | ¬ ∀ l, 0 < ω.2.1 l} = 0 := by
    rw [show {ω : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) | ¬ ∀ l, 0 < ω.2.1 l} =
        Set.univ ×ˢ ({γ : Fin M → ℝ | ¬ ∀ l, 0 < γ l} ×ˢ Set.univ) by ext; simp]
    dsimp only [P]; rw [coopChannelMeasure_def, Measure.prod_prod, Measure.prod_prod,
      ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω_SR lam_SR), zero_mul, mul_zero]
  rw [outageProb_def, coopOutageEvent_def, measureReal_biUnion_finset₀ (fun _ hr₁ _ hr₂ hne ↦
      measure_mono_null (t := {ω | ¬ ∀ l, 0 < ω.2.1 l}) (fun _ ⟨h1, h2⟩ hp ↦
        disjoint_broadcastEvent_of_nonneg hr₁ hr₂ hne (fun l ↦ (hp l).le) ⟨h1.1, h2.1⟩) hnull)
    (fun r _ ↦ (measurableSet_outageSlice K r R).nullMeasurableSet)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let E : Set ((Fin M → ℝ) × (Fin M → ℝ)) := {p | accMutualInfo K r p.1 p.2 ≤ R}
  have hE : MeasurableSet E := measurableSet_le (measurable_accMutualInfo K r) measurable_const
  rw [MeasureTheory.measureReal_def, show P (A r) = ((bealieuGammaMeasure m Ω_SD lam_SD).prod
      (bealieuGammaMeasure m Ω_RD lam_RD)) E *
        bealieuGammaMeasure m Ω_SR lam_SR (broadcastEvent K r R) by
    dsimp only [P]
    rw [coopChannelMeasure_def, Measure.prod_apply (measurableSet_outageSlice K r R),
      show (fun x ↦ ((bealieuGammaMeasure m Ω_SR lam_SR).prod (bealieuGammaMeasure m Ω_RD lam_RD))
        (Prod.mk x ⁻¹' A r)) = fun x ↦ bealieuGammaMeasure m Ω_SR lam_SR (broadcastEvent K r R) *
          bealieuGammaMeasure m Ω_RD lam_RD (Prod.mk x ⁻¹' E) from funext fun x ↦ by
        rw [show Prod.mk x ⁻¹' A r = broadcastEvent K r R ×ˢ (Prod.mk x ⁻¹' E) from rfl,
          Measure.prod_prod], lintegral_const_mul _ (measurable_measure_prodMk_left hE),
      ← Measure.prod_apply hE, mul_comm], ENNReal.toReal_mul]; rfl
end Papers.arxiv_2209_10946
end
