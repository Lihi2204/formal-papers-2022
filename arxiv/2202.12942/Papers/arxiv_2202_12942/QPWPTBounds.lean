module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Younus Bhat, Aamir Hamid Dar, Didar
   Urynbassarova, Altyn Urynbassarova, "Quadratic phase wave packet transform", arXiv:2202.12942
   (v1), https://arxiv.org/abs/2202.12942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12942.QPWPT
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Pointwise Hölder, $L^2$ Boundedness, and Minkowski $L^p_\beta$ Inequalities for the QP-WPT

This module formalizes the norm inequalities of Subsection 3.1 (`main.tex:345–397`) of
`main.tex` (`arXiv:2202.12942v1`), *"Quadratic phase wave packet
transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn Urynbassarova,
under standard Lean axioms.

## Main declarations

* Hölder pointwise bounds (`\label{lem bdd}`): `eLpNorm_qpwptAtom_ennreal`,
  `norm_qpwptFun_le_ennreal`, `norm_qpwptFun_le`, `norm_qpwptFun_le_one_top`.
* Pointwise $L^2(\mathbb{R})$ boundedness (`main.tex:366–374`): `norm_qpwpt_le`,
  `norm_qpwptFun_le_two`.
* Minkowski $L^p_\beta$ integral inequalities (`main.tex:375–397`): `eLpNorm_qpwptFun_beta_le`,
  `memLp_qpwptFun_beta`, `toReal_eLpNorm_qpwptFun_beta_le`.

## Source correspondence

Corresponds to Lemma 3.1, Theorem 3.3 (pointwise $L^2$ bound), and Theorem 3.4 (`main.tex:347–397`)
in Subsection 3.1 of `main.tex` (`arXiv:2202.12942v1`):

* Lemma 3.1 (`\label{lem bdd}`, `\eqref{eqn bdd}`): `eLpNorm_qpwptAtom_ennreal`,
  `norm_qpwptFun_le_ennreal`, `norm_qpwptFun_le`, `norm_qpwptFun_le_one_top`.
* Theorem 3.3 (`main.tex:366–374`, pointwise form; bounded operator `qpwptCLM` in
  `QPWPTMoyalRecon.lean`): `norm_qpwpt_le`, `norm_qpwptFun_le_two`.
* Theorem 3.4 (`main.tex:375–397`): `eLpNorm_qpwptFun_beta_le`, `memLp_qpwptFun_beta`,
  `toReal_eLpNorm_qpwptFun_beta_le`.

See `README.md#formalization-notes` for details on the modulus `|b|` in `|√(b / (2π i))| =
√(|b| / (2π))` when `b < 0` and the `α^{1/p - 1/2}` wavelet dilation scaling in Lemma 3.1.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_qpwptAtom (μ : QPFTParam) (ψ : ℝ → ℂ) (ξ β α t : ℝ) :
    ‖qpwptAtom μ ψ ξ β α t‖ =
      Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖dilateWavelet α ψ (t - β)‖ := by
  rw [qpwptAtom_apply, norm_mul, norm_mul, norm_star, norm_qpftConst, norm_exp_neg_I_ofReal,
    mul_one]

private lemma quasiMeasurePreserving_sub_div {α : ℝ} (hα : 0 < α) (β : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ (t - β) / α) volume volume := by
  have h1 := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
  have h2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hα.ne')
  have hcomp : (fun t : ℝ ↦ (t - β) / α) = (fun u : ℝ ↦ α⁻¹ • u) ∘ (fun t : ℝ ↦ t - β) := by
    ext t; simp [div_eq_inv_mul]
  rw [hcomp]
  exact h2.comp h1

/-! ### Lemma 3.1: Pointwise Hölder Bounds (`\label{lem bdd}`) -/

/-- `ℝ≥0∞`-exponent `L^p` norm scaling of `qpwptAtom μ ψ ξ β α` for `α > 0` and `1 ≤ p < ∞`. -/
theorem eLpNorm_qpwptAtom_ennreal (μ : QPFTParam) (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (qpwptAtom μ ψ ξ β α) p volume =
      ENNReal.ofReal (Real.sqrt (|μ.b| / (2 * Real.pi)) * α ^ (1 / p.toReal - 1 / 2)) *
        eLpNorm ψ p volume := by
  have hp_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt hp1
  have h := eLpNorm_qpwptAtom μ ψ hα ξ β hp_real
  rwa [ENNReal.ofReal_toReal hpt] at h

/-- `ℝ≥0∞`-exponent Hölder bound covering all `p ∈ [1, ∞)` including the `p = 1, q = ∞` endpoint:
`‖qpwptFun μ ψ f ξ β α‖ ≤ α^{1/p - 1/2} √(|μ.b| / (2π)) ‖ψ‖_{L^p} ‖f‖_{L^q}`. -/
theorem norm_qpwptFun_le_ennreal (μ : QPFTParam) {ψ f : ℝ → ℂ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {α : ℝ} (hα : 0 < α)
    (hψ : MemLp ψ p volume) (hf : MemLp f q volume) (ξ β : ℝ) :
    ‖qpwptFun μ ψ f ξ β α‖ ≤
      α ^ (1 / p.toReal - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi)) *
        (eLpNorm ψ p volume).toReal * (eLpNorm f q volume).toReal := by
  let : ENNReal.HolderTriple p q 1 := hpq
  let atomc : ℝ → ℂ := fun t ↦ star (qpwptAtom μ ψ ξ β α t)
  have hatom0_asm : AEStronglyMeasurable (qpwptAtom μ ψ ξ β α) volume := by
    have heq : qpwptAtom μ ψ ξ β α = fun t : ℝ ↦ star (qpftConst μ.b) *
        Complex.exp (-Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ +
            (μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β)) : ℝ) : ℂ)) *
        (((Real.sqrt α)⁻¹ : ℂ) * ψ ((t - β) / α)) := by
      ext t; rw [qpwptAtom_apply, dilateWavelet_apply]
    rw [heq]
    refine (by fun_prop : Continuous _).aestronglyMeasurable.mul ?_
    exact (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_div hα β)).const_mul _
  have hatom_asm : AEStronglyMeasurable atomc volume := hatom0_asm.star
  have hsmul_asm : AEStronglyMeasurable (atomc • f) volume :=
    hatom_asm.smul hf.aestronglyMeasurable
  have hatom_norm : eLpNorm atomc p volume =
      ENNReal.ofReal (α ^ (1 / p.toReal - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi))) *
        eLpNorm ψ p volume := by
    have hnorm_eq : eLpNorm atomc p volume = eLpNorm (qpwptAtom μ ψ ξ β α) p volume :=
      eLpNorm_congr_norm_ae hatom_asm hatom0_asm
        (.of_forall fun t ↦ norm_star (qpwptAtom μ ψ ξ β α t))
    rw [hnorm_eq, eLpNorm_qpwptAtom_ennreal μ ψ hα ξ β hp1 hpt, mul_comm (Real.sqrt _)]
  have hen : ‖qpwptFun μ ψ f ξ β α‖ₑ ≤
      ENNReal.ofReal (α ^ (1 / p.toReal - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi))) *
        eLpNorm ψ p volume * eLpNorm f q volume := by
    rw [qpwptFun_eq_integral_qpwptAtom]
    calc ‖∫ t : ℝ, f t * star (qpwptAtom μ ψ ξ β α t)‖ₑ
        ≤ ∫⁻ t : ℝ, ‖f t * star (qpwptAtom μ ψ ξ β α t)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t : ℝ, ‖(atomc • f) t‖ₑ := by
          refine lintegral_congr fun t ↦ ?_
          change ‖f t * atomc t‖ₑ = ‖atomc t * f t‖ₑ
          rw [mul_comm]
      _ = eLpNorm (atomc • f) 1 volume := (eLpNorm_one_eq_lintegral_eNorm hsmul_asm).symm
      _ ≤ eLpNorm atomc p volume * eLpNorm f q volume :=
          eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one
      _ = ENNReal.ofReal (α ^ (1 / p.toReal - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi))) *
            eLpNorm ψ p volume * eLpNorm f q volume := by rw [hatom_norm]
  have hfin : ENNReal.ofReal (α ^ (1 / p.toReal - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi))) *
      eLpNorm ψ p volume * eLpNorm f q volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.eLpNorm_lt_top.ne)
      hf.eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hfin hen
  have hc : 0 ≤ α ^ (1 / p.toReal - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi)) :=
    mul_nonneg (Real.rpow_nonneg hα.le _) (Real.sqrt_nonneg _)
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htr

/-- Pointwise Hölder bound for `qpwptFun`: for conjugate exponents `p, q ∈ (1, ∞)` and `α > 0`,
`‖qpwptFun μ ψ f ξ β α‖ ≤ α^{1/p - 1/2} √(|μ.b| / (2π)) ‖ψ‖_{L^p} ‖f‖_{L^q}`. -/
theorem norm_qpwptFun_le (μ : QPFTParam) {ψ f : ℝ → ℂ} {p q : ℝ}
    (hpq : p.HolderConjugate q) {α : ℝ} (hα : 0 < α)
    (hψ : MemLp ψ (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal q) volume)
    (ξ β : ℝ) :
    ‖qpwptFun μ ψ f ξ β α‖ ≤
      α ^ (1 / p - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi)) *
        (eLpNorm ψ (ENNReal.ofReal p) volume).toReal *
        (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  obtain ⟨hp_gt1, hinv⟩ := Real.holderConjugate_iff.mp hpq
  obtain ⟨hq_gt1, _⟩ := Real.holderConjugate_iff.mp hpq.symm
  have hp0 : 0 < p := zero_lt_one.trans hp_gt1
  have hq0 : 0 < q := zero_lt_one.trans hq_gt1
  have hpq_enn : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
      hinv, ENNReal.ofReal_one]
  have h := norm_qpwptFun_le_ennreal μ hpq_enn (ENNReal.one_le_ofReal.mpr hp_gt1.le)
    ENNReal.ofReal_ne_top hα hψ hf ξ β
  rwa [ENNReal.toReal_ofReal hp0.le] at h

/-- Endpoint `p = 1, q = ∞` pointwise Hölder bound for `qpwptFun`:
`‖qpwptFun μ ψ f ξ β α‖ ≤ α^{1/2} √(|μ.b| / (2π)) ‖ψ‖_{L¹} ‖f‖_{L^∞}`. -/
theorem norm_qpwptFun_le_one_top (μ : QPFTParam) {ψ f : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hψ : MemLp ψ 1 volume) (hf : MemLp f ⊤ volume) (ξ β : ℝ) :
    ‖qpwptFun μ ψ f ξ β α‖ ≤
      Real.sqrt α * Real.sqrt (|μ.b| / (2 * Real.pi)) *
        (eLpNorm ψ 1 volume).toReal * (eLpNorm f ⊤ volume).toReal := by
  have h := norm_qpwptFun_le_ennreal μ inferInstance le_rfl ENNReal.one_ne_top hα hψ hf ξ β
  have hpow : α ^ (1 / (1 : ℝ≥0∞).toReal - 1 / 2) = Real.sqrt α := by
    rw [ENNReal.toReal_one, show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rwa [hpow] at h

/-! ### Pointwise Boundedness on `L²(ℝ)` -/

/-- Pointwise `L²` bound on `qpwpt μ ψ f hα`:
`‖qpwpt μ ψ f hα ξ β‖ ≤ √(|μ.b| / (2π)) * ‖ψ‖ * ‖f‖`. -/
theorem norm_qpwpt_le (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (ξ β : ℝ) :
    ‖qpwpt μ ψ f hα ξ β‖ ≤ Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖ψ‖ * ‖f‖ := by
  rw [qpwpt_apply]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_qpwptAtomLp])

/-- Pointwise `L²` bound on `qpwptFun μ ψ f ξ β α` for `ψ, f ∈ L²(ℝ, ℂ)` and `α > 0`. -/
theorem norm_qpwptFun_le_two (μ : QPFTParam) {ψ f : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hψ : MemLp ψ 2 volume) (hf : MemLp f 2 volume) (ξ β : ℝ) :
    ‖qpwptFun μ ψ f ξ β α‖ ≤
      Real.sqrt (|μ.b| / (2 * Real.pi)) * (eLpNorm ψ 2 volume).toReal *
        (eLpNorm f 2 volume).toReal := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h := norm_qpwptFun_le μ hpq hα (h2 ▸ hψ) (h2 ▸ hf) ξ β
  simpa only [← h2, sub_self, Real.rpow_zero, one_mul] using h

/-! ### Theorem 3.4: `L^p_β` Minkowski Integral Inequality (`main.tex:375–397`) -/

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun β : ℝ ↦ t - β) (volume : Measure ℝ) (volume : Measure ℝ) := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) t).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma aestronglyMeasurable_qpwptIntegrand_prod (μ : QPFTParam) {ψ f : ℝ → ℂ} {p : ℝ≥0∞}
    {α : ℝ} (hα : 0 < α) (hψ : MemLp ψ p volume) (hf : Integrable f volume) (ξ : ℝ) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.2 * star (qpwptAtom μ ψ ξ q.1 α q.2))
      ((volume : Measure ℝ).prod volume) := by
  have hqmp : QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ (q.2 - q.1) / α)
      ((volume : Measure ℝ).prod volume) volume :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop)
      (.of_forall fun β ↦ quasiMeasurePreserving_sub_div hα β)
  have hψ_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ψ ((q.2 - q.1) / α))
      ((volume : Measure ℝ).prod volume) :=
    hψ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hatom : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ qpwptAtom μ ψ ξ q.1 α q.2)
      ((volume : Measure ℝ).prod volume) := by
    have heq : (fun q : ℝ × ℝ ↦ qpwptAtom μ ψ ξ q.1 α q.2) = fun q : ℝ × ℝ ↦
        (star (qpftConst μ.b) * Complex.exp (-Complex.I *
          ((μ.a * q.2 ^ 2 + μ.b * q.2 * ξ + μ.c * ξ ^ 2 + μ.d * q.2 + μ.e * ξ +
            (μ.a * (q.2 ^ 2 - q.1 ^ 2) + μ.d * (q.2 - q.1)) : ℝ) : ℂ)) *
          ((Real.sqrt α)⁻¹ : ℂ)) * ψ ((q.2 - q.1) / α) := by
      ext q; rw [qpwptAtom_apply, dilateWavelet_apply]; ring
    rw [heq]
    exact (by fun_prop : Continuous _).aestronglyMeasurable.mul hψ_prod
  exact hf.aestronglyMeasurable.comp_snd.mul hatom.star

private lemma aestronglyMeasurable_qpwptFun_beta (μ : QPFTParam) {ψ f : ℝ → ℂ} {p : ℝ≥0∞}
    {α : ℝ} (hα : 0 < α) (hψ : MemLp ψ p volume) (hf : Integrable f volume) (ξ : ℝ) :
    AEStronglyMeasurable (fun β : ℝ ↦ qpwptFun μ ψ f ξ β α) volume := by
  have hprod := aestronglyMeasurable_qpwptIntegrand_prod μ hα hψ hf ξ
  refine hprod.integral_prod_right'.congr (.of_forall fun β ↦ ?_)
  exact (qpwptFun_eq_integral_qpwptAtom μ ψ f ξ β α).symm

/-- Minkowski `L^p_β` seminorm bound: for `1 ≤ p`, `α > 0`, `ψ ∈ L^p(ℝ)`, and `f ∈ L¹(ℝ)`,
`‖β ↦ qpwptFun μ ψ f ξ β α‖_{L^p} ≤ α^{1/p - 1/2} √(|μ.b| / (2π)) ‖ψ‖_{L^p} ‖f‖_{L¹}`. -/
theorem eLpNorm_qpwptFun_beta_le (μ : QPFTParam) {ψ f : ℝ → ℂ} {p : ℝ} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) (hψ : MemLp ψ (ENNReal.ofReal p) volume) (hf : Integrable f volume)
    (ξ : ℝ) :
    eLpNorm (fun β : ℝ ↦ qpwptFun μ ψ f ξ β α) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (α ^ (1 / p - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi))) *
        eLpNorm ψ (ENNReal.ofReal p) volume * eLpNorm f 1 volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_net : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hasm := aestronglyMeasurable_qpwptFun_beta μ hα hψ hf ξ
  have hprod := aestronglyMeasurable_qpwptIntegrand_prod μ hα hψ hf ξ
  let k : ℝ → ℝ → ℝ≥0∞ := fun β t ↦ ‖f t * star (qpwptAtom μ ψ ξ β α t)‖ₑ
  have hk_meas : AEMeasurable (Function.uncurry k) ((volume : Measure ℝ).prod volume) :=
    hprod.eNorm
  let cb : ℝ := Real.sqrt (|μ.b| / (2 * Real.pi))
  have hcb : 0 ≤ cb := Real.sqrt_nonneg _
  have hdil_asm : AEStronglyMeasurable (dilateWavelet α ψ) volume := by
    have hfun : dilateWavelet α ψ = fun y : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ) * ψ ((y - 0) / α) := by
      ext y; rw [dilateWavelet_apply, sub_zero]
    rw [hfun]
    exact (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_div hα 0)).const_mul _
  have hslice : ∀ t : ℝ, (∫⁻ β : ℝ, k β t ^ p) ^ (1 / p) =
      (ENNReal.ofReal (α ^ (1 / p - 1 / 2) * cb) * eLpNorm ψ (ENNReal.ofReal p) volume) *
        ‖f t‖ₑ := fun t ↦ by
    have hpt : (fun β : ℝ ↦ k β t ^ p) = fun β : ℝ ↦
        (ENNReal.ofReal cb * ‖f t‖ₑ) ^ p * ‖dilateWavelet α ψ (t - β)‖ₑ ^ p := by
      ext β
      dsimp only [k]
      rw [← ofReal_norm, norm_mul, norm_star, norm_qpwptAtom,
        show ‖f t‖ * (Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖dilateWavelet α ψ (t - β)‖) =
          (cb * ‖f t‖) * ‖dilateWavelet α ψ (t - β)‖ by dsimp only [cb]; ring,
        ENNReal.ofReal_mul (mul_nonneg hcb (norm_nonneg _)), ENNReal.ofReal_mul hcb, ofReal_norm,
        ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    have hfin_c : (ENNReal.ofReal cb * ‖f t‖ₑ) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
    have hshift : ∫⁻ β : ℝ, ‖dilateWavelet α ψ (t - β)‖ₑ ^ p =
        ∫⁻ y : ℝ, ‖dilateWavelet α ψ y‖ₑ ^ p :=
      (measurePreserving_sub_left_real t).lintegral_comp_emb (measurableEmbedding_subLeft t)
        (fun y : ℝ ↦ ‖dilateWavelet α ψ y‖ₑ ^ p)
    have hdil_norm : (∫⁻ y : ℝ, ‖dilateWavelet α ψ y‖ₑ ^ p) ^ (1 / p) =
        ENNReal.ofReal (α ^ (1 / p - 1 / 2)) * eLpNorm ψ (ENNReal.ofReal p) volume := by
      have heq0 : eLpNorm (dilateWavelet α ψ) (ENNReal.ofReal p) volume =
          (∫⁻ y : ℝ, ‖dilateWavelet α ψ y‖ₑ ^ p) ^ (1 / p) := by
        rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_net hdil_asm, eLpNorm', ENNReal.toReal_ofReal hp0.le]
      have htr0 : dilateWavelet α ψ = fun y : ℝ ↦ dilateWavelet α ψ (y - 0) := by ext y; simp
      rw [← heq0, htr0, eLpNorm_dilateWavelet_translate ψ hα 0 hp]
    rw [hpt, lintegral_const_mul' _ _ hfin_c, hshift,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, hdil_norm]
    calc ENNReal.ofReal cb * ‖f t‖ₑ *
          (ENNReal.ofReal (α ^ (1 / p - 1 / 2)) * eLpNorm ψ (ENNReal.ofReal p) volume)
        = (ENNReal.ofReal (α ^ (1 / p - 1 / 2)) * ENNReal.ofReal cb) *
            eLpNorm ψ (ENNReal.ofReal p) volume * ‖f t‖ₑ := by ring
      _ = ENNReal.ofReal (α ^ (1 / p - 1 / 2) * cb) *
            eLpNorm ψ (ENNReal.ofReal p) volume * ‖f t‖ₑ := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _)]
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_net hasm, eLpNorm', ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ β : ℝ, ‖qpwptFun μ ψ f ξ β α‖ₑ ^ p) ^ (1 / p)
      ≤ (∫⁻ β : ℝ, (∫⁻ t : ℝ, k β t) ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun β ↦ ?_) (by positivity)
        rw [qpwptFun_eq_integral_qpwptAtom]
        exact ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hp0.le
    _ ≤ ∫⁻ t : ℝ, (∫⁻ β : ℝ, k β t ^ p) ^ (1 / p) :=
        TauCeti.lintegral_Lp_lintegral_le hk_meas hp
    _ = ENNReal.ofReal (α ^ (1 / p - 1 / 2) * cb) * eLpNorm ψ (ENNReal.ofReal p) volume *
          eLpNorm f 1 volume := by
        simp_rw [hslice]
        have hconst_fin : ENNReal.ofReal (α ^ (1 / p - 1 / 2) * cb) *
            eLpNorm ψ (ENNReal.ofReal p) volume ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.eLpNorm_lt_top.ne
        rw [lintegral_const_mul' _ _ hconst_fin,
          eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-- `L^p(ℝ)` membership in the translation variable `β` for `1 ≤ p`, `α > 0`, `ψ ∈ L^p(ℝ)`, and
`f ∈ L¹(ℝ)`. -/
theorem memLp_qpwptFun_beta (μ : QPFTParam) {ψ f : ℝ → ℂ} {p : ℝ} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) (hψ : MemLp ψ (ENNReal.ofReal p) volume) (hf : Integrable f volume)
    (ξ : ℝ) :
    MemLp (fun β : ℝ ↦ qpwptFun μ ψ f ξ β α) (ENNReal.ofReal p) volume := by
  rw [memLp_iff]
  exact (eLpNorm_qpwptFun_beta_le μ hp hα hψ hf ξ).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ.eLpNorm_lt_top)
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top

/-- Real-norm `L^p_β` Minkowski integral bound for `qpwptFun` when `1 ≤ p` and `α > 0`. -/
theorem toReal_eLpNorm_qpwptFun_beta_le (μ : QPFTParam) {ψ f : ℝ → ℂ} {p : ℝ} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) (hψ : MemLp ψ (ENNReal.ofReal p) volume) (hf : Integrable f volume)
    (ξ : ℝ) :
    (eLpNorm (fun β : ℝ ↦ qpwptFun μ ψ f ξ β α) (ENNReal.ofReal p) volume).toReal ≤
      α ^ (1 / p - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi)) *
        (eLpNorm ψ (ENNReal.ofReal p) volume).toReal * ∫ t : ℝ, ‖f t‖ := by
  have hfin : ENNReal.ofReal (α ^ (1 / p - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi))) *
      eLpNorm ψ (ENNReal.ofReal p) volume * eLpNorm f 1 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.eLpNorm_lt_top.ne)
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hfin (eLpNorm_qpwptFun_beta_le μ hp hα hψ hf ξ)
  have hc : 0 ≤ α ^ (1 / p - 1 / 2) * Real.sqrt (|μ.b| / (2 * Real.pi)) :=
    mul_nonneg (Real.rpow_nonneg hα.le _) (Real.sqrt_nonneg _)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable] at htr

end

end Papers.arxiv_2202_12942
