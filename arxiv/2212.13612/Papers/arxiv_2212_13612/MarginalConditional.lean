module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v1),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.MatrixPrelims
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Marginal and Conditional Priors for Compound-Symmetric Half-Precision Entries

Formalizes Section 3.3 (`\label{sec:marg_cond}`, Theorem `\label{thm:distribution}`) and
Appendix C of `arXiv:2212.13612v1` under standard Lean axioms:

1. **Hypergeometric special-function identities (Appendix C.1)**: real Kummer first
   transformation `\label{Kummer_transform}` (`kummer_transform_real`) and unit-parameter
   reduction of Gauss's hypergeometric series `\label{spec_case}`
   (`ordinaryHypergeometric_self_right`).
2. **Shifted and scaled Kummer-Beta distribution (Appendix C.2, Lemma `\label{noncentral_kb}`)**:
   explicit density (`noncentral_kb_pdf`), affine pushforward law (`noncentral_kb_hasLaw`), and
   negative-scale reflection identity (`noncentral_kb_neg_scale`).
3. **Marginal-conditional factorization of the half-precision prior (Appendix C.3)**: exact
   product decomposition of `csPrecPriorPDFReal` into a convolved-Gamma marginal density for
   $\eta_1$ and an affine Kummer-Beta conditional density for $\eta_2 \mid \eta_1$
   (`csPrecPriorPDFReal_eq_mul_cond_marg`), together with marginalization integrals over
   $\mathbb{R}$ and $(-\eta_1/(d-1), \eta_1)$.
4. **Distributional representation (Section 3.3 & Appendix C, Theorem `\label{thm:distribution}`)**:
   marginal convolved-Gamma law of $\eta_1$ (`csPrecPriorMeasure_map_fst`), moment-generating
   function of $\eta_2$ (`mgf_snd_csPrecPriorMeasure`), composition-product disintegration via
   `csCondPrecKernel`, and pushforward law under $\mathbf{C}_d$ (`thm_distribution`).

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`):
  * Section 3.3, Appendix C.4 Theorem 3:
    `csCondPrecKernel`, `csPrecPriorMeasure_map_fst`, `mgf_snd_csPrecPriorMeasure`,
    `csPrecPriorMeasure_eq_withDensity`, `csPrecPriorMeasure_eq_compProd`,
    `hasLaw_csLinTrans_eq_csPrecPriorMeasure`, `thm_distribution`.
  * Appendix C.1: `kummer_transform_real`,
    `kummer_transform_real_of_pos`, `ordinaryHypergeometric_self_right`,
    `ordinaryHypergeometric_self_right_of_pos`.
  * Appendix C.2: `noncentral_kb_pdf`, `noncentral_kb_hasLaw`,
    `noncentral_kb_neg_scale_eq`, `noncentral_kb_neg_scale`, `noncentral_kb_hasLaw_of_neg`.
  * Appendix C.3: `csPrecPriorPDFReal_eq_mul_cond_marg`, `integral_csPrecPriorPDFReal_snd`,
    `integral_Ioo_csPrecPriorPDFReal_snd`.

## Formalization Notes

Two typographical errors in Appendix C.4 (`\label{thm:distribution}`, `arXiv:2212.13612v1`) are
repaired in the formalized statements:
1. In the convolved-Gamma parameterization of $\eta_1$, the source swapped the second and third
   arguments (`(m + 2) / 2` and `β₁ - β₂ / (d - 1)`); the genuine marginal law is
   $C\Gamma\bigl(\frac{m(d-1)+2}{2},\, \beta_1 - \frac{\beta_2}{d-1},\, \frac{m+2}{2},\,
   -\frac{d\beta_2}{d-1}\bigr)$.
2. In the MGF derivation for $\eta_2$, the convergence interval was printed as
   $(\beta_2 - (d-1)\beta_1,\, \beta_2 - \beta_1)$; the condition $-\beta_1 < \beta_2 - t <
   (d-1)\beta_1$ gives the open interval $(\beta_2 - (d-1)\beta_1,\, \beta_1 + \beta_2)$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2212_13612

/-! ### 1. Hypergeometric Special-Function Identities (Appendix C.1) -/

section HypergeometricIdentities

private lemma not_natCast_add_eq_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (b : ℂ) + n ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Kummer's first transformation on `ℝ`** (Appendix C.1):
`Re(₁F₁(a; b; z)) = exp(z) * Re(₁F₁(b - a; b; -z))` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummer_transform_real (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) (z : ℝ) :
    (Complex.kummerM a b z).re = Real.exp z * (Complex.kummerM (b - a) b (-z)).re := by
  have htr := Complex.kummerM_kummer_transform (a : ℂ) hb (z : ℂ)
  have hexp : Complex.exp (z : ℂ) = ((Real.exp z : ℝ) : ℂ) := (Complex.ofReal_exp z).symm
  rw [hexp] at htr
  rw [htr, Complex.re_ofReal_mul]

/-- Real Kummer transformation specialized to `0 < b`. -/
theorem kummer_transform_real_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    (Complex.kummerM a b z).re = Real.exp z * (Complex.kummerM (b - a) b (-z)).re :=
  kummer_transform_real a (not_natCast_add_eq_zero_of_pos hb) z

/-- **Gauss hypergeometric diagonal reduction** (Appendix C.1):
`₂F₁(a, b; b; x) = (1 - x) ^ (-a)` for `|x| < 1` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem ordinaryHypergeometric_self_right (a : ℝ) {b x : ℝ}
    (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric a b b x = (1 - x) ^ (-a) := by
  have hb' : ∀ n : ℕ, b + (n : ℝ) ≠ 0 := fun n h ↦ hb n (by exact_mod_cast h)
  rw [Real.ordinaryHypergeometric_euler_transform a b hb' hx, sub_self,
    show b - a - b = -a by ring]
  have hzero : ordinaryHypergeometric (b - a) (0 : ℝ) b x = 1 := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [ascPochhammer_ne_zero_eval_zero ℝ hn]
  rw [hzero, mul_one]

/-- Gauss hypergeometric diagonal reduction specialized to `0 < b`. -/
theorem ordinaryHypergeometric_self_right_of_pos (a : ℝ) {b x : ℝ}
    (hb : 0 < b) (hx : |x| < 1) :
    ordinaryHypergeometric a b b x = (1 - x) ^ (-a) :=
  ordinaryHypergeometric_self_right a (not_natCast_add_eq_zero_of_pos hb) hx

end HypergeometricIdentities

/-! ### 2. Shifted and Scaled Kummer-Beta Distribution (Appendix C.2) -/

section ShiftedKummerBeta

/-- **Density of the shifted and scaled Kummer-Beta distribution** (Appendix C.2, Lemma
`\label{noncentral_kb}`): on `(b, a + b)` for `0 < α`, `0 < β`, `0 < a`, the density of
`Y = a * X + b` is `exp(λ b / a) / (a^(α + β - 1) Z(α, β, λ)) (y - b)^(α - 1) (a + b - y)^(β - 1)
exp(-λ y / a)`. -/
theorem noncentral_kb_pdf {α β lam a b y : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hy : y ∈ Set.Ioo b (a + b)) :
    ProbabilityTheory.kummerBetaAffinePDFReal α β lam a b y =
      Real.exp (lam * b / a) / (a ^ (α + β - 1) * ProbabilityTheory.kummerBetaNorm α β lam) *
        (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1) * Real.exp (-lam / a * y) := by
  rw [ProbabilityTheory.kummerBetaAffinePDFReal_of_mem_Ioo hα hβ ha hy, neg_div, neg_mul]

/-- **Law of an affine transformation of a Kummer-Beta random variable** (Appendix C.2, Lemma
`\label{noncentral_kb}`): if `X ~ KB(α, β, λ)` and `0 < a`, then `a * X + b` has law
`kummerBetaAffineMeasure α β lam a b`. -/
theorem noncentral_kb_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β lam a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (b : ℝ)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.kummerBetaMeasure α β lam) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ a * X ω + b)
      (ProbabilityTheory.kummerBetaAffineMeasure α β lam a b) P := by
  have hfun : (fun ω ↦ a * X ω + b) = (fun x : ℝ ↦ b + a * x) ∘ X := by
    ext ω
    exact add_comm _ _
  rw [hfun, ProbabilityTheory.kummerBetaAffineMeasure_of_pos hα hβ ha]
  exact (ProbabilityTheory.hasLaw_map
    (by fun_prop : Measurable fun x : ℝ ↦ b + a * x).aemeasurable).comp hX

/-- Algebraic rewriting `b + a * x = (b + a) + (-a) * (1 - x)` for negative scaling
(Appendix C.2, remark following Lemma `\label{noncentral_kb}`). -/
theorem noncentral_kb_neg_scale_eq (a b x : ℝ) :
    b + a * x = (b + a) + (-a) * (1 - x) := by
  ring

/-- **Negative-scale pushforward of `kummerBetaMeasure`** (Appendix C.2, remark following Lemma
`\label{noncentral_kb}`): for `a < 0`, pushing `KB(α, β, λ)` forward by `x ↦ b + a * x` yields
`kummerBetaAffineMeasure β α (-lam) (-a) (b + a)`. -/
theorem noncentral_kb_neg_scale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ)
    {a : ℝ} (ha : a < 0) (b : ℝ) :
    (ProbabilityTheory.kummerBetaMeasure α β lam).map (fun x ↦ b + a * x) =
      ProbabilityTheory.kummerBetaAffineMeasure β α (-lam) (-a) (b + a) := by
  have hcomp : (fun x : ℝ ↦ b + a * x) =
      (fun u : ℝ ↦ (b + a) + (-a) * u) ∘ (fun x : ℝ ↦ 1 - x) := by
    ext x
    exact noncentral_kb_neg_scale_eq a b x
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.kummerBetaMeasure_map_one_sub hα hβ lam,
    ProbabilityTheory.kummerBetaAffineMeasure_of_pos hβ hα (neg_pos.mpr ha)]

/-- Distributional form of negative scaling for `X ~ KB(α, β, λ)` when `a < 0`. -/
theorem noncentral_kb_hasLaw_of_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β lam a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : a < 0) (b : ℝ)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.kummerBetaMeasure α β lam) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ b + a * X ω)
      (ProbabilityTheory.kummerBetaAffineMeasure β α (-lam) (-a) (b + a)) P := by
  have hfun : (fun ω ↦ b + a * X ω) = (fun x : ℝ ↦ b + a * x) ∘ X := rfl
  rw [hfun, ← noncentral_kb_neg_scale hα hβ lam ha b]
  exact (ProbabilityTheory.hasLaw_map
    (by fun_prop : Measurable fun x : ℝ ↦ b + a * x).aemeasurable).comp hX

end ShiftedKummerBeta

/-! ### 3. Marginal-Conditional Density Factorization (Appendix C.3) -/

section DensityFactorization

private lemma sub_one_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  linarith

private lemma natCast_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) := by
  have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  linarith

private lemma shape₁_pos {m : ℝ} (hm : 0 < m) : 0 < (m + 2) / 2 := by positivity

private lemma shape₂_pos {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) :
    0 < (m * ((d : ℝ) - 1) + 2) / 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  positivity

private lemma rate₁_pos {β₁ β₂ : ℝ} (hlow : -β₁ < β₂) : 0 < β₁ + β₂ := by linarith

private lemma convolvedGamma_rate_pos {d : ℕ} (hd : 2 ≤ d) {β₁ β₂ : ℝ}
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    0 < β₁ - β₂ / ((d : ℝ) - 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  rw [show β₁ - β₂ / ((d : ℝ) - 1) = (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) by
    field_simp [hd1.ne']]
  exact div_pos (sub_pos.mpr hhigh) hd1

private lemma convolvedGamma_rate_sub_offset {d : ℕ} (hd : 2 ≤ d) (β₁ β₂ : ℝ) :
    (β₁ - β₂ / ((d : ℝ) - 1)) - (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) = β₁ + β₂ := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hd).ne'
  field_simp [hd1]
  ring

private lemma convolvedGamma_offset_lt_rate {d : ℕ} (hd : 2 ≤ d) {β₁ β₂ : ℝ}
    (hlow : -β₁ < β₂) :
    -((d : ℝ) * β₂) / ((d : ℝ) - 1) < β₁ - β₂ / ((d : ℝ) - 1) := by
  have := convolvedGamma_rate_sub_offset hd β₁ β₂
  linarith

private lemma convolvedGamma_rate_rpow {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    (β₁ - β₂ / ((d : ℝ) - 1)) ^ ((m * ((d : ℝ) - 1) + 2) / 2) =
      (((d : ℝ) - 1) * β₁ - β₂) ^ ((m * ((d : ℝ) - 1) + 2) / 2) /
        ((d : ℝ) - 1) ^ ((m * ((d : ℝ) - 1) + 2) / 2) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  rw [show β₁ - β₂ / ((d : ℝ) - 1) = (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) by
    field_simp [hd1.ne']]
  exact Real.div_rpow (sub_pos.mpr hhigh).le hd1.le _

/-- **Marginal-conditional density factorization** (Appendix C.3): for `2 ≤ d`, `0 < m`,
`0 < β₁`, `-β₁ < β₂ < (d - 1)β₁`, `0 < η₁`, and `η₂ : ℝ`, `csPrecPriorPDFReal d m β₁ β₂ η₁ η₂`
equals the product of the marginal convolved-Gamma density at `η₁` and the shifted/scaled
Kummer-Beta conditional density at `η₂`. -/
theorem csPrecPriorPDFReal_eq_mul_cond_marg {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ η₁ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (hη₁ : 0 < η₁) (η₂ : ℝ) :
    csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ =
      ProbabilityTheory.convolvedGammaPDFReal
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) η₁ *
      ProbabilityTheory.kummerBetaAffinePDFReal
        ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1))
        ((d : ℝ) * η₁ / ((d : ℝ) - 1)) (-η₁ / ((d : ℝ) - 1)) η₂ := by
  have hd0 : (0 : ℝ) < (d : ℝ) := natCast_pos_of_two_le hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  have hα_pos : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := shape₂_pos hd hm
  have hlam_pos : 0 < (m + 2) / 2 := shape₁_pos hm
  have hβ_pos : 0 < β₁ - β₂ / ((d : ℝ) - 1) := convolvedGamma_rate_pos hd hhigh
  have hδ_lt : -((d : ℝ) * β₂) / ((d : ℝ) - 1) < β₁ - β₂ / ((d : ℝ) - 1) :=
    convolvedGamma_offset_lt_rate hd hlow
  have ha_pos : 0 < (d : ℝ) * η₁ / ((d : ℝ) - 1) := by positivity
  have hab_eq : (d : ℝ) * η₁ / ((d : ℝ) - 1) + (-η₁ / ((d : ℝ) - 1)) = η₁ := by
    field_simp [hd1.ne']
    ring
  by_cases hη : (η₁, η₂) ∈ csCone d
  · obtain ⟨_, hlow_η, hhigh_η⟩ := (mem_csCone_iff d (η₁, η₂)).mp hη
    have hy_mem : η₂ ∈ Set.Ioo (-η₁ / ((d : ℝ) - 1))
        ((d : ℝ) * η₁ / ((d : ℝ) - 1) + (-η₁ / ((d : ℝ) - 1))) := by
      rw [hab_eq]
      exact ⟨hlow_η, hhigh_η⟩
    rw [csPrecPriorPDFReal_of_mem hd hm hβ₁ hlow hhigh hη, csPriorNormConst_def,
      ProbabilityTheory.convolvedGammaPDFReal_of_pos hα_pos hβ_pos hlam_pos hδ_lt hη₁,
      ProbabilityTheory.kummerBetaAffinePDFReal_of_mem_Ioo hlam_pos hα_pos ha_pos hy_mem,
      ProbabilityTheory.kummerBetaNorm_def, ProbabilityTheory.beta]
    have hnorm_pos := ProbabilityTheory.kummerBetaNorm_pos hlam_pos hα_pos
      (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1))
    rw [ProbabilityTheory.kummerBetaNorm_def] at hnorm_pos
    have hk_pos := pos_of_mul_pos_right hnorm_pos (ProbabilityTheory.beta_pos hlam_pos hα_pos).le
    have hk_eq : (Complex.kummerM (((m + 2) / 2 : ℝ) : ℂ)
        ((((m * ((d : ℝ) - 1) + 2) / 2 : ℝ) : ℂ) + (((m + 2) / 2 : ℝ) : ℂ))
        (((-((d : ℝ) * β₂) / ((d : ℝ) - 1) : ℝ) : ℂ) * (η₁ : ℂ))).re =
        (Complex.kummerM (((m + 2) / 2 : ℝ) : ℂ)
        ((((m + 2) / 2 : ℝ) : ℂ) + (((m * ((d : ℝ) - 1) + 2) / 2 : ℝ) : ℂ))
        (-((η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1) : ℝ) : ℂ))).re := by
      have harg : (((-((d : ℝ) * β₂) / ((d : ℝ) - 1) : ℝ) : ℂ) * (η₁ : ℂ)) =
          -((η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
        congr 1
        field_simp [hd1.ne']
      rw [add_comm (((m * ((d : ℝ) - 1) + 2) / 2 : ℝ) : ℂ), harg]
    have ha_pow : ((d : ℝ) * η₁ / ((d : ℝ) - 1)) ^ ((m + 2) / 2 + (m * ((d : ℝ) - 1) + 2) / 2 - 1) =
        ((d : ℝ) ^ ((m * (d : ℝ) + 2) / 2) * η₁ ^ ((m * (d : ℝ) + 2) / 2)) /
          ((d : ℝ) - 1) ^ ((m * (d : ℝ) + 2) / 2) := by
      rw [show (m + 2) / 2 + (m * ((d : ℝ) - 1) + 2) / 2 - 1 = (m * (d : ℝ) + 2) / 2 by ring,
        Real.div_rpow (mul_pos hd0 hη₁).le hd1.le, Real.mul_rpow hd0.le hη₁.le]
    have hy_sub_b : (η₂ - (-η₁ / ((d : ℝ) - 1))) ^ ((m + 2) / 2 - 1) =
        (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) / ((d : ℝ) - 1) ^ (m / 2) := by
      have hpos : 0 < η₁ + ((d : ℝ) - 1) * η₂ :=
        ((mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη).2
      rw [show (m + 2) / 2 - 1 = m / 2 by ring,
        show η₂ - (-η₁ / ((d : ℝ) - 1)) = (η₁ + ((d : ℝ) - 1) * η₂) / ((d : ℝ) - 1) by
          field_simp [hd1.ne']; ring,
        Real.div_rpow hpos.le hd1.le]
    have hexp_prod : Real.exp (-(β₁ - β₂ / ((d : ℝ) - 1)) * η₁) *
        (Real.exp (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1) * (-η₁ / ((d : ℝ) - 1)) /
            ((d : ℝ) * η₁ / ((d : ℝ) - 1))) *
          Real.exp (-(η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1) /
            ((d : ℝ) * η₁ / ((d : ℝ) - 1)) * η₂))) =
        Real.exp (-β₁ * η₁ - β₂ * η₂) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hd0.ne', hd1.ne', hη₁.ne']
      ring
    have hd1_rpow : ((d : ℝ) - 1) ^ ((m * (d : ℝ) + 2) / 2) =
        ((d : ℝ) - 1) ^ ((m * ((d : ℝ) - 1) + 2) / 2) * ((d : ℝ) - 1) ^ (m / 2) := by
      rw [← Real.rpow_add hd1]
      congr 1
      ring
    rw [convolvedGamma_rate_sub_offset hd β₁ β₂, hab_eq,
      show (m * ((d : ℝ) - 1) + 2) / 2 - 1 = m * ((d : ℝ) - 1) / 2 by ring,
      show (m * ((d : ℝ) - 1) + 2) / 2 + (m + 2) / 2 - 1 = (m * (d : ℝ) + 2) / 2 by ring,
      hk_eq, convolvedGamma_rate_rpow hd hhigh, ha_pow, hy_sub_b, hd1_rpow,
      add_comm ((m * ((d : ℝ) - 1) + 2) / 2) ((m + 2) / 2), ← hexp_prod]
    have hΓ1 : Real.Gamma ((m * ((d : ℝ) - 1) + 2) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hα_pos).ne'
    have hΓ2 : Real.Gamma ((m + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hlam_pos).ne'
    have hΓsum : Real.Gamma ((m + 2) / 2 + (m * ((d : ℝ) - 1) + 2) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos hlam_pos hα_pos)).ne'
    have hd_pow_ne : (d : ℝ) ^ ((m * (d : ℝ) + 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hd0 _).ne'
    have hη₁_pow_ne : η₁ ^ ((m * (d : ℝ) + 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hη₁ _).ne'
    have hd1_a_ne : ((d : ℝ) - 1) ^ ((m * ((d : ℝ) - 1) + 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hd1 _).ne'
    have hd1_m_ne : ((d : ℝ) - 1) ^ (m / 2) ≠ 0 := (Real.rpow_pos_of_pos hd1 _).ne'
    have hk_ne : (Complex.kummerM (((m + 2) / 2 : ℝ) : ℂ)
        ((((m + 2) / 2 : ℝ) : ℂ) + (((m * ((d : ℝ) - 1) + 2) / 2 : ℝ) : ℂ))
        (-((β₂ * (d : ℝ) * η₁ / ((d : ℝ) - 1) : ℝ) : ℂ))).re ≠ 0 := by
      rw [show β₂ * (d : ℝ) * η₁ = η₁ * (d : ℝ) * β₂ by ring]
      exact hk_pos.ne'
    field_simp [hΓ1, hΓ2, hΓsum, hd_pow_ne, hη₁_pow_ne, hd1_a_ne, hd1_m_ne, hk_ne]
  · rw [csPrecPriorPDFReal_of_not_mem_cone hη]
    rw [mem_csCone_iff, not_and_or, not_and_or, not_lt, not_lt] at hη
    rcases hη with hle | hle | hge
    · linarith
    · rw [ProbabilityTheory.kummerBetaAffinePDFReal_of_le_left hle, mul_zero]
    · rw [ProbabilityTheory.kummerBetaAffinePDFReal_of_right_le
        (by rw [hab_eq]; exact not_lt.mp hge), mul_zero]

private lemma integral_kummerBetaAffinePDFReal_eq_one {α β lam a : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (b : ℝ) :
    ∫ y : ℝ, ProbabilityTheory.kummerBetaAffinePDFReal α β lam a b y = 1 := by
  have hnonneg : 0 ≤ᵐ[volume] ProbabilityTheory.kummerBetaAffinePDFReal α β lam a b :=
    Filter.Eventually.of_forall (ProbabilityTheory.kummerBetaAffinePDFReal_nonneg hα hβ ha b)
  have hmeas :
      AEStronglyMeasurable (ProbabilityTheory.kummerBetaAffinePDFReal α β lam a b) volume :=
    (ProbabilityTheory.stronglyMeasurable_kummerBetaAffinePDFReal α β lam a b).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  have hlint := ProbabilityTheory.lintegral_kummerBetaAffinePDF_eq_one hα hβ ha b (lam := lam)
  simp_rw [← ProbabilityTheory.kummerBetaAffinePDF_def]
  rw [hlint, ENNReal.toReal_one]

/-- **Marginalization of `csPrecPriorPDFReal` over `ℝ`** (Appendix C.3): integrating
`η₂ ↦ csPrecPriorPDFReal d m β₁ β₂ η₁ η₂` over `ℝ` yields the marginal convolved-Gamma density
at `η₁`. -/
theorem integral_csPrecPriorPDFReal_snd {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (η₁ : ℝ) :
    ∫ η₂ : ℝ, csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ =
      ProbabilityTheory.convolvedGammaPDFReal
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) η₁ := by
  by_cases hη₁ : 0 < η₁
  · have hd0 : (0 : ℝ) < (d : ℝ) := natCast_pos_of_two_le hd
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
    have hα_pos : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := by positivity
    have hlam_pos : 0 < (m + 2) / 2 := by positivity
    have ha_pos : 0 < (d : ℝ) * η₁ / ((d : ℝ) - 1) := by positivity
    have hfun : (fun η₂ : ℝ ↦ csPrecPriorPDFReal d m β₁ β₂ η₁ η₂) =
        fun η₂ ↦
          ProbabilityTheory.convolvedGammaPDFReal
            ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
            ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) η₁ *
          ProbabilityTheory.kummerBetaAffinePDFReal
            ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
            (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1))
            ((d : ℝ) * η₁ / ((d : ℝ) - 1)) (-η₁ / ((d : ℝ) - 1)) η₂ :=
      funext (csPrecPriorPDFReal_eq_mul_cond_marg hd hm hβ₁ hlow hhigh hη₁)
    rw [hfun, integral_const_mul,
      integral_kummerBetaAffinePDFReal_eq_one hlam_pos hα_pos ha_pos (-η₁ / ((d : ℝ) - 1)),
      mul_one]
  · have hle : η₁ ≤ 0 := not_lt.mp hη₁
    have hzero : (fun η₂ : ℝ ↦ csPrecPriorPDFReal d m β₁ β₂ η₁ η₂) = fun _ ↦ 0 := by
      ext η₂
      rw [csPrecPriorPDFReal_of_not_mem_cone]
      intro hmem
      linarith [((mem_csCone_iff d (η₁, η₂)).mp hmem).1]
    rw [hzero, integral_zero, ProbabilityTheory.convolvedGammaPDFReal_of_nonpos hle]

/-- **Marginalization of `csPrecPriorPDFReal` over `(-η₁ / (d - 1), η₁)`** (Appendix C.3):
integrating `η₂ ↦ csPrecPriorPDFReal d m β₁ β₂ η₁ η₂` over `Set.Ioo (-η₁ / (d - 1)) η₁` yields
the marginal convolved-Gamma density at `η₁`. -/
theorem integral_Ioo_csPrecPriorPDFReal_snd {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (η₁ : ℝ) :
    ∫ η₂ in Set.Ioo (-η₁ / ((d : ℝ) - 1)) η₁, csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ =
      ProbabilityTheory.convolvedGammaPDFReal
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) η₁ := by
  have heq : ∫ η₂ in Set.Ioo (-η₁ / ((d : ℝ) - 1)) η₁, csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ =
      ∫ η₂ : ℝ, csPrecPriorPDFReal d m β₁ β₂ η₁ η₂ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun η₂ hη₂ ↦ ?_
    rw [csPrecPriorPDFReal_of_not_mem_cone]
    intro hmem
    obtain ⟨_, h1, h2⟩ := (mem_csCone_iff d (η₁, η₂)).mp hmem
    exact hη₂ ⟨h1, h2⟩
  rw [heq, integral_csPrecPriorPDFReal_snd hd hm hβ₁ hlow hhigh η₁]

end DensityFactorization

/-! ### 4. Joint Distribution Theorem (Section 3.3 & Appendix C, Theorem `\label{thm:distribution}`)
-/

section JointDistribution

private lemma measurable_csLinTrans (d : ℕ) : Measurable (csLinTrans d) := by
  rw [csLinTrans_def]
  fun_prop

/-- Conditional Markov/s-finite kernel for $\eta_2 \mid \eta_1$ induced by the shifted/scaled
Kummer-Beta density on $(-\eta_1/(d - 1), \eta_1)$. -/
def csCondPrecKernel (d : ℕ) (m β₂ : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ volume)
    (fun η₁ η₂ ↦
      ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * η₁ / ((d : ℝ) - 1))
        (-η₁ / ((d : ℝ) - 1)) η₂)

/-- Definitional unfolding of `csCondPrecKernel`. -/
theorem csCondPrecKernel_def (d : ℕ) (m β₂ : ℝ) :
    csCondPrecKernel d m β₂ =
      ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ volume)
        (fun η₁ η₂ ↦
          ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
            (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * η₁ / ((d : ℝ) - 1))
            (-η₁ / ((d : ℝ) - 1)) η₂) := by
  rfl

private lemma measurable_csCondPrecPDF (d : ℕ) (m β₂ : ℝ) :
    Measurable (Function.uncurry fun η₁ η₂ : ℝ ↦
      ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * η₁ / ((d : ℝ) - 1))
        (-η₁ / ((d : ℝ) - 1)) η₂) := by
  let α : ℝ := (m + 2) / 2
  let β : ℝ := (m * ((d : ℝ) - 1) + 2) / 2
  have hnorm_cont : Continuous (fun lam : ℝ ↦ ProbabilityTheory.kummerBetaNorm α β lam) := by
    have hfun : (fun lam : ℝ ↦ ProbabilityTheory.kummerBetaNorm α β lam) =
        fun lam : ℝ ↦ ProbabilityTheory.beta α β *
          (Complex.kummerM (α : ℂ) ((α : ℂ) + (β : ℂ)) (-((lam : ℂ)))).re :=
      funext (ProbabilityTheory.kummerBetaNorm_def α β)
    rw [hfun]
    by_cases hαβ : ∀ n : ℕ, ((α : ℂ) + (β : ℂ)) + n ≠ 0
    · have han := Complex.analyticOnNhd_kummerM (α : ℂ) hαβ
      have hcont : Continuous (Complex.kummerM (α : ℂ) ((α : ℂ) + (β : ℂ))) :=
        continuousOn_univ.mp han.continuousOn
      have harg : Continuous (fun lam : ℝ ↦ -((lam : ℂ))) :=
        Complex.continuous_ofReal.neg
      exact continuous_const.mul (Complex.continuous_re.comp (hcont.comp harg))
    · have hconst : (fun lam : ℝ ↦ ProbabilityTheory.beta α β *
          (Complex.kummerM (α : ℂ) ((α : ℂ) + (β : ℂ)) (-((lam : ℂ)))).re) = fun _ ↦ 0 := by
        ext lam
        have hΓ : Complex.Gamma ((α + β : ℝ) : ℂ) = 0 := by
          push Not at hαβ
          obtain ⟨n, hn⟩ := hαβ
          rw [Complex.Gamma_eq_zero_iff]
          exact ⟨n, by push_cast; linear_combination hn⟩
        have hbeta0 : ProbabilityTheory.beta α β = 0 := by
          rw [ProbabilityTheory.beta]
          have hΓr : Real.Gamma (α + β) = 0 := by
            have := congr_arg Complex.re hΓ
            rw [Complex.Gamma_ofReal, Complex.ofReal_re, Complex.zero_re] at this
            exact this
          simp [hΓr]
        simp [hbeta0]
      rw [hconst]
      exact continuous_const
  have hreal_meas : Measurable (fun p : ℝ × ℝ ↦
      ProbabilityTheory.kummerBetaAffinePDFReal α β
        (p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * p.1 / ((d : ℝ) - 1))
        (-p.1 / ((d : ℝ) - 1)) p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦
        ProbabilityTheory.kummerBetaAffinePDFReal α β
          (p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * p.1 / ((d : ℝ) - 1))
          (-p.1 / ((d : ℝ) - 1)) p.2) = fun p ↦
        if 0 < α ∧ 0 < β ∧ 0 < (d : ℝ) * p.1 / ((d : ℝ) - 1) ∧
            -p.1 / ((d : ℝ) - 1) < p.2 ∧
            p.2 < (d : ℝ) * p.1 / ((d : ℝ) - 1) + (-p.1 / ((d : ℝ) - 1)) then
          Real.exp ((p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1)) * (-p.1 / ((d : ℝ) - 1)) /
              ((d : ℝ) * p.1 / ((d : ℝ) - 1))) /
            (((d : ℝ) * p.1 / ((d : ℝ) - 1)) ^ (α + β - 1) *
              ProbabilityTheory.kummerBetaNorm α β (p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1))) *
            (p.2 - (-p.1 / ((d : ℝ) - 1))) ^ (α - 1) *
            ((d : ℝ) * p.1 / ((d : ℝ) - 1) + (-p.1 / ((d : ℝ) - 1)) - p.2) ^ (β - 1) *
            Real.exp (-((p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1)) /
              ((d : ℝ) * p.1 / ((d : ℝ) - 1))) * p.2)
        else 0 :=
      funext fun p ↦ ProbabilityTheory.kummerBetaAffinePDFReal_def α β _ _ _ p.2
    rw [hfun]
    have hset : MeasurableSet {p : ℝ × ℝ |
        0 < α ∧ 0 < β ∧ 0 < (d : ℝ) * p.1 / ((d : ℝ) - 1) ∧
          -p.1 / ((d : ℝ) - 1) < p.2 ∧
          p.2 < (d : ℝ) * p.1 / ((d : ℝ) - 1) + (-p.1 / ((d : ℝ) - 1))} := by
      measurability
    refine Measurable.ite hset ?_ measurable_const
    have hnorm_meas : Measurable (fun p : ℝ × ℝ ↦
        ProbabilityTheory.kummerBetaNorm α β (p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1))) :=
      hnorm_cont.measurable.comp (by fun_prop)
    fun_prop
  have henn_eq : (Function.uncurry fun η₁ η₂ : ℝ ↦
      ProbabilityTheory.kummerBetaAffinePDF α β
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * η₁ / ((d : ℝ) - 1))
        (-η₁ / ((d : ℝ) - 1)) η₂) = fun p : ℝ × ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.kummerBetaAffinePDFReal α β
        (p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * p.1 / ((d : ℝ) - 1))
        (-p.1 / ((d : ℝ) - 1)) p.2) :=
    funext fun p ↦ ProbabilityTheory.kummerBetaAffinePDF_def α β _ _ _ p.2
  rw [henn_eq]
  exact hreal_meas.ennreal_ofReal

/-- Evaluation of `csCondPrecKernel d m β₂` at `0 < η₁` for `2 ≤ d` and `0 < m` recovers the
shifted/scaled Kummer-Beta probability measure on `(-η₁ / (d - 1), η₁)`. -/
@[simp, grind =]
theorem csCondPrecKernel_apply {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m)
    (β₂ : ℝ) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    csCondPrecKernel d m β₂ η₁ =
      ProbabilityTheory.kummerBetaAffineMeasure
        ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1))
        ((d : ℝ) * η₁ / ((d : ℝ) - 1)) (-η₁ / ((d : ℝ) - 1)) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := natCast_pos_of_two_le hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  have hm2 : 0 < m + 2 := by linarith
  have hmd : 0 < m * ((d : ℝ) - 1) + 2 := by positivity
  have hlam_pos : 0 < (m + 2) / 2 := div_pos hm2 zero_lt_two
  have hα_pos : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := div_pos hmd zero_lt_two
  have ha_pos : 0 < (d : ℝ) * η₁ / ((d : ℝ) - 1) := div_pos (mul_pos hd0 hη₁) hd1
  rw [csCondPrecKernel_def,
    ProbabilityTheory.Kernel.withDensity_apply _ (measurable_csCondPrecPDF d m β₂),
    ProbabilityTheory.Kernel.const_apply,
    ProbabilityTheory.kummerBetaAffineMeasure_eq_withDensity hlam_pos hα_pos _ ha_pos]

/-- **Marginal law of `η₁`** (Section 3.3 & Appendix C, Theorem `\label{thm:distribution}`):
under `csPrecPriorMeasure d m β₁ β₂`, the first coordinate `η₁` follows the convolved-Gamma
distribution `CΓ((m(d - 1) + 2)/2, β₁ - β₂/(d - 1), (m + 2)/2, -d β₂/(d - 1))`. -/
theorem csPrecPriorMeasure_map_fst {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    (csPrecPriorMeasure d m β₁ β₂).map Prod.fst =
      ProbabilityTheory.convolvedGammaMeasure
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) := by
  have hα₁ : 0 < (m + 2) / 2 := shape₁_pos hm
  have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := shape₂_pos hd hm
  have hr₁ : 0 < β₁ + β₂ := rate₁_pos hlow
  have hr₂ : 0 < β₁ - β₂ / ((d : ℝ) - 1) := convolvedGamma_rate_pos hd hhigh
  have hδ_lt : -((d : ℝ) * β₂) / ((d : ℝ) - 1) < β₁ - β₂ / ((d : ℝ) - 1) :=
    convolvedGamma_offset_lt_rate hd hlow
  let γ₁ := ProbabilityTheory.gammaMeasure ((m + 2) / 2) (β₁ + β₂)
  let γ₂ := ProbabilityTheory.gammaMeasure ((m * ((d : ℝ) - 1) + 2) / 2)
    (β₁ - β₂ / ((d : ℝ) - 1))
  have : IsProbabilityMeasure γ₁ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα₁ hr₁
  have : IsProbabilityMeasure γ₂ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα₂ hr₂
  rw [csPrecPriorMeasure_def, csGammaLinearPriorMeasure_def,
    Measure.map_map measurable_fst (measurable_csLinTrans d)]
  have hcomp : Prod.fst ∘ csLinTrans d = fun y : ℝ × ℝ ↦ y.1 + y.2 := by
    ext y; simp [csLinTrans_apply]
  rw [hcomp]
  change γ₁ ∗ γ₂ = _
  rw [Measure.conv_comm,
    ProbabilityTheory.convolvedGammaMeasure_eq_conv_gammaMeasure hα₂ hr₂ hα₁ hδ_lt,
    convolvedGamma_rate_sub_offset hd β₁ β₂]

/-- **Moment-generating function of `η₂`** (Appendix C.4, proof of Theorem
`\label{thm:distribution}`, with the upper endpoint repaired to `β₁ + β₂`): for
`t ∈ (β₂ - (d - 1)β₁, β₁ + β₂)`, the MGF of `η₂` under `csPrecPriorMeasure d m β₁ β₂` factors
as the product of the MGFs of `Y₁` and `-Y₂ / (d - 1)`. -/
theorem mgf_snd_csPrecPriorMeasure {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ t : ℝ}
    (hm : 0 < m) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (ht : t ∈ Set.Ioo (β₂ - ((d : ℝ) - 1) * β₁) (β₁ + β₂)) :
    ProbabilityTheory.mgf Prod.snd (csPrecPriorMeasure d m β₁ β₂) t =
      ((β₁ + β₂) / (β₁ + β₂ - t)) ^ ((m + 2) / 2) *
        ((((d : ℝ) - 1) * β₁ - β₂) / (((d : ℝ) - 1) * β₁ - β₂ + t)) ^
          ((m * ((d : ℝ) - 1) + 2) / 2) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  have hα₁ : 0 < (m + 2) / 2 := shape₁_pos hm
  have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := shape₂_pos hd hm
  have hr₁ : 0 < β₁ + β₂ := rate₁_pos hlow
  have hr₂ : 0 < β₁ - β₂ / ((d : ℝ) - 1) := convolvedGamma_rate_pos hd hhigh
  let γ₁ := ProbabilityTheory.gammaMeasure ((m + 2) / 2) (β₁ + β₂)
  let γ₂ := ProbabilityTheory.gammaMeasure ((m * ((d : ℝ) - 1) + 2) / 2)
    (β₁ - β₂ / ((d : ℝ) - 1))
  have : IsProbabilityMeasure γ₁ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα₁ hr₁
  have : IsProbabilityMeasure γ₂ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα₂ hr₂
  rw [csPrecPriorMeasure_def, csGammaLinearPriorMeasure_def,
    ProbabilityTheory.mgf_map (measurable_csLinTrans d).aemeasurable (by fun_prop)]
  have hcomp : Prod.snd ∘ csLinTrans d =
      (Prod.fst : ℝ × ℝ → ℝ) + (fun y : ℝ × ℝ ↦ (-((d : ℝ) - 1)⁻¹) * y.2) := by
    ext y; simp only [Function.comp_apply, csLinTrans_apply, Pi.add_apply]; ring
  rw [hcomp]
  have hfst_law : ProbabilityTheory.HasLaw (Prod.fst : ℝ × ℝ → ℝ) γ₁ (γ₁.prod γ₂) := by
    simpa [Measure.map_fst_prod] using
      ProbabilityTheory.hasLaw_map (P := γ₁.prod γ₂) measurable_fst.aemeasurable
  have hsnd_law : ProbabilityTheory.HasLaw (Prod.snd : ℝ × ℝ → ℝ) γ₂ (γ₁.prod γ₂) := by
    simpa [Measure.map_snd_prod] using
      ProbabilityTheory.hasLaw_map (P := γ₁.prod γ₂) measurable_snd.aemeasurable
  have hindep : ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ)
      (fun y : ℝ × ℝ ↦ (-((d : ℝ) - 1)⁻¹) * y.2) (γ₁.prod γ₂) :=
    ((ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hfst_law hsnd_law).mpr
      ProbabilityTheory.HasLaw.id).comp measurable_id (measurable_const_mul _)
  rw [hindep.mgf_add' measurable_fst.aestronglyMeasurable (by fun_prop),
    ProbabilityTheory.mgf_const_mul,
    ← ProbabilityTheory.mgf_id_map measurable_fst.aemeasurable, hfst_law.map_eq,
    ← ProbabilityTheory.mgf_id_map measurable_snd.aemeasurable, hsnd_law.map_eq]
  have ht₂ : -((d : ℝ) - 1)⁻¹ * t < β₁ - β₂ / ((d : ℝ) - 1) := by
    rw [neg_mul, neg_lt]
    have hdiv := div_lt_div_of_pos_right (show -t < ((d : ℝ) - 1) * β₁ - β₂ by linarith [ht.1]) hd1
    have : (((d : ℝ) - 1) * β₁ - β₂) / ((d : ℝ) - 1) = β₁ - β₂ / ((d : ℝ) - 1) := by
      field_simp [hd1.ne']
    linarith [show -t / ((d : ℝ) - 1) = -(((d : ℝ) - 1)⁻¹ * t) by ring]
  rw [TauCeti.Probability.mgf_id_gammaMeasure hα₁ hr₁ ht.2,
    TauCeti.Probability.mgf_id_gammaMeasure hα₂ hr₂ ht₂]
  have hden₂ : 0 < ((d : ℝ) - 1) * β₁ - β₂ + t := by linarith [ht.1]
  have hbase₁ : 0 < (β₁ + β₂) / (β₁ + β₂ - t) := div_pos hr₁ (sub_pos.mpr ht.2)
  have hbase₂ : 0 < (((d : ℝ) - 1) * β₁ - β₂) / (((d : ℝ) - 1) * β₁ - β₂ + t) :=
    div_pos (sub_pos.mpr hhigh) hden₂
  rw [show 1 - t / (β₁ + β₂) = ((β₁ + β₂) / (β₁ + β₂ - t))⁻¹ by
        field_simp [hr₁.ne', (sub_pos.mpr ht.2).ne'],
      show 1 - -((d : ℝ) - 1)⁻¹ * t / (β₁ - β₂ / ((d : ℝ) - 1)) =
          ((((d : ℝ) - 1) * β₁ - β₂) / (((d : ℝ) - 1) * β₁ - β₂ + t))⁻¹ by
        field_simp [hd1.ne', hr₂.ne', (sub_pos.mpr hhigh).ne', hden₂.ne']; ring,
      ← Real.rpow_neg_one, ← Real.rpow_mul hbase₁.le,
      ← Real.rpow_neg_one, ← Real.rpow_mul hbase₂.le]
  simp only [neg_mul, neg_neg, one_mul]

private lemma jacobian_gamma_prod_eq_csPrecPriorPDF {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (η₁ η₂ : ℝ) :
    ENNReal.ofReal (((d : ℝ) - 1) / (d : ℝ)) *
      (ProbabilityTheory.gammaPDF ((m + 2) / 2) (β₁ + β₂)
        ((η₁ + ((d : ℝ) - 1) * η₂) / (d : ℝ)) *
       ProbabilityTheory.gammaPDF ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((((d : ℝ) - 1) / (d : ℝ)) * (η₁ - η₂))) =
      ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ η₁ η₂) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := natCast_pos_of_two_le hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  have hα₁ : 0 < (m + 2) / 2 := shape₁_pos hm
  have hα₂ : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := shape₂_pos hd hm
  have hr₁ : 0 < β₁ + β₂ := rate₁_pos hlow
  change ENNReal.ofReal (((d : ℝ) - 1) / (d : ℝ)) *
      (ENNReal.ofReal (ProbabilityTheory.gammaPDFReal ((m + 2) / 2) (β₁ + β₂)
        ((η₁ + ((d : ℝ) - 1) * η₂) / (d : ℝ))) *
       ENNReal.ofReal (ProbabilityTheory.gammaPDFReal ((m * ((d : ℝ) - 1) + 2) / 2)
        (β₁ - β₂ / ((d : ℝ) - 1)) ((((d : ℝ) - 1) / (d : ℝ)) * (η₁ - η₂)))) =
    ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ η₁ η₂)
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gammaPDFReal_nonneg hα₁ hr₁ _),
    ← ENNReal.ofReal_mul (div_pos hd1 hd0).le]
  congr 1
  by_cases hη : (η₁, η₂) ∈ csCone d
  · obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
    have hy₁ : 0 < (η₁ + ((d : ℝ) - 1) * η₂) / (d : ℝ) := div_pos hsum hd0
    have hy₂ : 0 < (((d : ℝ) - 1) / (d : ℝ)) * (η₁ - η₂) := mul_pos (div_pos hd1 hd0) hsub
    rw [csPrecPriorPDFReal_of_mem hd hm hβ₁ hlow hhigh hη, csPriorNormConst_def,
      TauCeti.Probability.gammaPDFReal_of_nonneg hy₁.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hy₂.le]
    have hy₁_pow : ((η₁ + ((d : ℝ) - 1) * η₂) / (d : ℝ)) ^ ((m + 2) / 2 - 1) =
        (η₁ + ((d : ℝ) - 1) * η₂) ^ (m / 2) / (d : ℝ) ^ (m / 2) := by
      rw [show (m + 2) / 2 - 1 = m / 2 by ring, Real.div_rpow hsum.le hd0.le]
    have hy₂_pow : ((((d : ℝ) - 1) / (d : ℝ)) * (η₁ - η₂)) ^
        ((m * ((d : ℝ) - 1) + 2) / 2 - 1) =
        (((d : ℝ) - 1) ^ (m * ((d : ℝ) - 1) / 2) / (d : ℝ) ^ (m * ((d : ℝ) - 1) / 2)) *
          (η₁ - η₂) ^ (m * ((d : ℝ) - 1) / 2) := by
      rw [show (m * ((d : ℝ) - 1) + 2) / 2 - 1 = m * ((d : ℝ) - 1) / 2 by ring,
        Real.mul_rpow (div_pos hd1 hd0).le hsub.le, Real.div_rpow hd1.le hd0.le]
    have hexp : Real.exp (-((β₁ + β₂) * ((η₁ + ((d : ℝ) - 1) * η₂) / (d : ℝ)))) *
        Real.exp (-((β₁ - β₂ / ((d : ℝ) - 1)) * ((((d : ℝ) - 1) / (d : ℝ)) * (η₁ - η₂)))) =
        Real.exp (-β₁ * η₁ - β₂ * η₂) := by
      rw [← Real.exp_add]; congr 1; field_simp [hd0.ne', hd1.ne']; ring
    have hd_rpow : (d : ℝ) ^ ((m * (d : ℝ) + 2) / 2) =
        (d : ℝ) * (d : ℝ) ^ (m / 2) * (d : ℝ) ^ (m * ((d : ℝ) - 1) / 2) := by
      rw [show (m * (d : ℝ) + 2) / 2 = 1 + m / 2 + m * ((d : ℝ) - 1) / 2 by ring,
        Real.rpow_add hd0, Real.rpow_add hd0, Real.rpow_one]
    have hd1_rpow : ((d : ℝ) - 1) ^ ((m * ((d : ℝ) - 1) + 2) / 2) =
        ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (m * ((d : ℝ) - 1) / 2) := by
      rw [show (m * ((d : ℝ) - 1) + 2) / 2 = 1 + m * ((d : ℝ) - 1) / 2 by ring,
        Real.rpow_add hd1, Real.rpow_one]
    rw [hy₁_pow, hy₂_pow, convolvedGamma_rate_rpow hd hhigh, hd_rpow, hd1_rpow, ← hexp]
    have hΓ1 : Real.Gamma ((m + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα₁).ne'
    have hΓ2 : Real.Gamma ((m * ((d : ℝ) - 1) + 2) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hα₂).ne'
    have hdm_ne : (d : ℝ) ^ (m / 2) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
    have hdmd1_ne : (d : ℝ) ^ (m * ((d : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
    have hd1m_ne : ((d : ℝ) - 1) ^ (m * ((d : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hd1 _).ne'
    field_simp [hd0.ne', hd1.ne', hΓ1, hΓ2, hdm_ne, hdmd1_ne, hd1m_ne]
  · rw [csPrecPriorPDFReal_of_not_mem_cone hη]
    have hnot : ¬ (0 < (η₁ + ((d : ℝ) - 1) * η₂) / (d : ℝ) ∧
        0 < (((d : ℝ) - 1) / (d : ℝ)) * (η₁ - η₂)) := by
      rintro ⟨h1, h2⟩; apply hη; rw [mem_csCone_iff_sub_pos hd]
      exact ⟨pos_of_mul_pos_right h2 (div_pos hd1 hd0).le, (div_pos_iff_of_pos_right hd0).mp h1⟩
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h1 | h2
    · rcases lt_or_eq_of_le h1 with hlt | heq
      · simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hlt]
      · rw [heq, TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl,
          Real.zero_rpow (by linarith)]; ring
    · rcases lt_or_eq_of_le h2 with hlt | heq
      · simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hlt]
      · rw [heq, TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl,
          Real.zero_rpow (by nlinarith)]; ring

private lemma gammaMeasure_prod_eq_withDensity {α₁ r₁ α₂ r₂ : ℝ} :
    (ProbabilityTheory.gammaMeasure α₁ r₁).prod (ProbabilityTheory.gammaMeasure α₂ r₂) =
      (volume.prod volume).withDensity
        (fun y : ℝ × ℝ ↦ ProbabilityTheory.gammaPDF α₁ r₁ y.1 *
          ProbabilityTheory.gammaPDF α₂ r₂ y.2) := by
  have hg₁_meas : Measurable (ProbabilityTheory.gammaPDF α₁ r₁) :=
    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
  have hg₂_meas : Measurable (ProbabilityTheory.gammaPDF α₂ r₂) :=
    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
  ext t ht
  rw [Measure.prod_apply ht, withDensity_apply _ ht, ← lintegral_indicator ht,
    lintegral_prod (t.indicator (fun a : ℝ × ℝ ↦
      ProbabilityTheory.gammaPDF α₁ r₁ a.1 * ProbabilityTheory.gammaPDF α₂ r₂ a.2))
      (((hg₁_meas.comp measurable_fst).mul
        (hg₂_meas.comp measurable_snd)).indicator ht).aemeasurable,
    ProbabilityTheory.gammaMeasure]
  have hgm_meas : Measurable (fun x : ℝ ↦
      (ProbabilityTheory.gammaMeasure α₂ r₂) (Prod.mk x ⁻¹' t)) :=
    (ProbabilityTheory.Kernel.const ℝ
      (ProbabilityTheory.gammaMeasure α₂ r₂)).measurable_kernel_prodMk_left ht
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hg₁_meas hgm_meas]
  refine lintegral_congr fun y₁ ↦ ?_
  rw [Pi.mul_apply, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (measurable_prodMk_left ht),
    ← lintegral_indicator (measurable_prodMk_left ht),
    ← lintegral_const_mul'' _ (hg₂_meas.indicator (measurable_prodMk_left ht)).aemeasurable]
  refine lintegral_congr fun y₂ ↦ ?_
  by_cases hy : (y₁, y₂) ∈ t
  · have hy' : y₂ ∈ Prod.mk y₁ ⁻¹' t := hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
  · have hy' : y₂ ∉ Prod.mk y₁ ⁻¹' t := hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', mul_zero]

private lemma csPrecPriorPDF_eq_prod_marginal_cond {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁)
    (η₁ η₂ : ℝ) :
    ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ η₁ η₂) =
      ProbabilityTheory.convolvedGammaPDF
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) η₁ *
      ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * η₁ / ((d : ℝ) - 1))
        (-η₁ / ((d : ℝ) - 1)) η₂ := by
  by_cases hη₁ : 0 < η₁
  · rw [ProbabilityTheory.convolvedGammaPDF_def, ProbabilityTheory.kummerBetaAffinePDF_def,
      ← ENNReal.ofReal_mul (ProbabilityTheory.convolvedGammaPDFReal_nonneg _ _ _ _ _),
      csPrecPriorPDFReal_eq_mul_cond_marg hd hm hβ₁ hlow hhigh hη₁ η₂]
  · rw [ProbabilityTheory.convolvedGammaPDF_of_nonpos (not_lt.mp hη₁), zero_mul,
      csPrecPriorPDFReal_of_not_mem_cone, ENNReal.ofReal_zero]
    intro hmem
    linarith [((mem_csCone_iff d (η₁, η₂)).mp hmem).1]

/-- **Joint Lebesgue density of `csPrecPriorMeasure`** (Appendix C.3): for `2 ≤ d`, `0 < m`,
`0 < β₁`, and `-β₁ < β₂ < (d - 1)β₁`, `csPrecPriorMeasure d m β₁ β₂` has density
`ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)` with respect to `volume.prod volume`. -/
theorem csPrecPriorMeasure_eq_withDensity {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    csPrecPriorMeasure d m β₁ β₂ =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := natCast_pos_of_two_le hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := sub_one_pos_of_two_le hd
  let g₁ := ProbabilityTheory.gammaPDF ((m + 2) / 2) (β₁ + β₂)
  let g₂ := ProbabilityTheory.gammaPDF ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
  have hg₁_meas : Measurable g₁ :=
    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
  have hg₂_meas : Measurable g₂ :=
    (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
  have hpdf_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) := by
    have hjac : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) =
        fun p ↦ ENNReal.ofReal (((d : ℝ) - 1) / (d : ℝ)) *
          (g₁ ((p.1 + ((d : ℝ) - 1) * p.2) / (d : ℝ)) *
            g₂ ((((d : ℝ) - 1) / (d : ℝ)) * (p.1 - p.2))) :=
      funext fun p ↦ (jacobian_gamma_prod_eq_csPrecPriorPDF hd hm hβ₁ hlow hhigh p.1 p.2).symm
    rw [hjac]
    exact measurable_const.mul ((hg₁_meas.comp (by fun_prop)).mul (hg₂_meas.comp (by fun_prop)))
  have hlin_meas : Measurable (csLinTrans d) := measurable_csLinTrans d
  ext s hs
  rw [csPrecPriorMeasure_def, csGammaLinearPriorMeasure_def,
    Measure.map_apply hlin_meas hs,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hpdf_meas.indicator hs).aemeasurable]
  let F : ℝ × ℝ → ℝ≥0∞ := (csLinTrans d ⁻¹' s).indicator (fun p ↦ g₁ p.1 * g₂ p.2)
  have hF_meas : Measurable F :=
    ((hg₁_meas.comp measurable_fst).mul (hg₂_meas.comp measurable_snd)).indicator (hlin_meas hs)
  rw [gammaMeasure_prod_eq_withDensity, withDensity_apply _ (hlin_meas hs),
    ← lintegral_indicator (hlin_meas hs), lintegral_prod _ hF_meas.aemeasurable]
  let F₂ : ℝ → ℝ → ℝ≥0∞ := fun y₁ y₂ ↦ F (y₁, y₂)
  have hF₂_meas : Measurable (Function.uncurry F₂) := hF_meas
  change ∫⁻ y₁ : ℝ, ∫⁻ y₂ : ℝ, F₂ y₁ y₂ =
    ∫⁻ η₁ : ℝ, ∫⁻ η₂ : ℝ, s.indicator
      (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) (η₁, η₂)
  rw [lintegral_lintegral_swap hF₂_meas.aemeasurable]
  have hstep1 : ∀ y₂ : ℝ, ∫⁻ y₁ : ℝ, F₂ y₁ y₂ = ∫⁻ η₁ : ℝ, F (η₁ - y₂, y₂) := fun y₂ ↦ by
    simpa only [F₂, add_sub_cancel_right] using
      lintegral_add_right_eq_self (μ := volume) (fun η₁ : ℝ ↦ F (η₁ - y₂, y₂)) y₂
  simp_rw [hstep1]
  have hF1_meas : Measurable (Function.uncurry fun η₁ y₂ : ℝ ↦ F (η₁ - y₂, y₂)) :=
    hF_meas.comp (by fun_prop)
  rw [← lintegral_lintegral_swap hF1_meas.aemeasurable]
  refine lintegral_congr fun η₁ ↦ ?_
  let slope : ℝ := -(d : ℝ) / ((d : ℝ) - 1)
  have hslope_ne : slope ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd0.ne') hd1.ne'
  have habs_slope : ENNReal.ofReal |slope| = ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1)) := by
    congr 1; dsimp only [slope]; rw [abs_div, abs_neg, abs_of_pos hd0, abs_of_pos hd1]
  have hmap_smul : Measure.map (fun z : ℝ ↦ slope * z) volume =
      ENNReal.ofReal |slope|⁻¹ • volume := by
    simpa [smul_eq_mul, Module.finrank_self] using
      Measure.map_addHaar_smul (E := ℝ) volume hslope_ne
  have hinner : ∫⁻ η₂ : ℝ, s.indicator
      (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) (η₁, η₂) =
      ∫⁻ y₂ : ℝ, s.indicator
        (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2))
        (η₁, η₁ + slope * y₂) * ENNReal.ofReal |slope| := by
    have hg_meas : Measurable (fun z : ℝ ↦ s.indicator
        (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) (η₁, η₁ + z)) :=
      (hpdf_meas.indicator hs).comp (by fun_prop)
    have h1 : ∫⁻ y₂ : ℝ, s.indicator
        (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2))
        (η₁, η₁ + slope * y₂) =
        ENNReal.ofReal |slope|⁻¹ * ∫⁻ z : ℝ, s.indicator
          (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) (η₁, η₁ + z) := by
      have hmap := lintegral_map (μ := volume) hg_meas (measurable_const_mul slope)
      rw [hmap_smul, lintegral_smul_measure] at hmap
      simpa [smul_eq_mul] using hmap.symm
    have h2 := lintegral_add_left_eq_self (μ := volume)
      (fun z : ℝ ↦ s.indicator
        (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) (η₁, z)) η₁
    have hinv_mul : ENNReal.ofReal |slope| * ENNReal.ofReal |slope|⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hslope_ne),
        ENNReal.ofReal_one]
    have hg_slope : Measurable (fun y₂ : ℝ ↦ s.indicator
        (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2))
        (η₁, η₁ + slope * y₂)) :=
      (hpdf_meas.indicator hs).comp (by fun_prop)
    rw [← h2, lintegral_mul_const'' (μ := volume) (ENNReal.ofReal |slope|) hg_slope.aemeasurable,
      h1, mul_comm _ (ENNReal.ofReal |slope|), ← mul_assoc, hinv_mul, one_mul]
  rw [hinner]
  refine lintegral_congr fun y₂ ↦ ?_
  have hη₂_def : η₁ + slope * y₂ = η₁ - ((d : ℝ) / ((d : ℝ) - 1)) * y₂ := by
    dsimp only [slope]; ring
  have hlin_pt : csLinTrans d (η₁ - y₂, y₂) = (η₁, η₁ + slope * y₂) := by
    rw [hη₂_def, csLinTrans_apply]
    ext <;> dsimp only
    · ring
    · field_simp [hd1.ne']; ring
  have hinv_pt : csLinTransInv d (η₁, η₁ + slope * y₂) = (η₁ - y₂, y₂) := by
    rw [← hlin_pt, csLinTransInv_csLinTrans hd]
  have hy1_eq : (η₁ + ((d : ℝ) - 1) * (η₁ + slope * y₂)) / (d : ℝ) = η₁ - y₂ := by
    simpa only [csLinTransInv_apply] using congr_arg Prod.fst hinv_pt
  have hy2_eq : (((d : ℝ) - 1) / (d : ℝ)) * (η₁ - (η₁ + slope * y₂)) = y₂ := by
    simpa only [csLinTransInv_apply] using congr_arg Prod.snd hinv_pt
  by_cases hmem : (η₁, η₁ + slope * y₂) ∈ s
  · have hmem' : (η₁ - y₂, y₂) ∈ csLinTrans d ⁻¹' s := by rwa [mem_preimage, hlin_pt]
    dsimp only [F]
    rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, habs_slope]
    dsimp only
    have hjac := jacobian_gamma_prod_eq_csPrecPriorPDF hd hm hβ₁ hlow hhigh η₁ (η₁ + slope * y₂)
    rw [hy1_eq, hy2_eq] at hjac
    have hj_mul : ENNReal.ofReal (((d : ℝ) - 1) / (d : ℝ)) *
        ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1)) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg hd1.le hd0.le),
        show ((d : ℝ) - 1) / (d : ℝ) * ((d : ℝ) / ((d : ℝ) - 1)) = 1 by
          field_simp [hd0.ne', hd1.ne'], ENNReal.ofReal_one]
    rw [← hjac, mul_comm (ENNReal.ofReal (((d : ℝ) - 1) / (d : ℝ))), mul_assoc, hj_mul, mul_one]
  · have hmem' : (η₁ - y₂, y₂) ∉ csLinTrans d ⁻¹' s := by rwa [mem_preimage, hlin_pt]
    dsimp only [F]
    rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, zero_mul]

/-- **Composition-product disintegration of `csPrecPriorMeasure`** (Section 3.3 & Appendix C.3):
`csPrecPriorMeasure d m β₁ β₂` equals the composition-product of the marginal convolved-Gamma
measure for `η₁` and the conditional affine Kummer-Beta kernel `csCondPrecKernel d m β₂`. -/
theorem csPrecPriorMeasure_eq_compProd {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    csPrecPriorMeasure d m β₁ β₂ =
      (ProbabilityTheory.convolvedGammaMeasure
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1))) ⊗ₘ
        (csCondPrecKernel d m β₂) := by
  have hα_pos : 0 < (m * ((d : ℝ) - 1) + 2) / 2 := shape₂_pos hd hm
  have hlam_pos : 0 < (m + 2) / 2 := shape₁_pos hm
  have hβ_pos : 0 < β₁ - β₂ / ((d : ℝ) - 1) := convolvedGamma_rate_pos hd hhigh
  have hδ_lt : -((d : ℝ) * β₂) / ((d : ℝ) - 1) < β₁ - β₂ / ((d : ℝ) - 1) :=
    convolvedGamma_offset_lt_rate hd hlow
  let μ_marg := ProbabilityTheory.convolvedGammaMeasure
    ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
    ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1))
  have : IsProbabilityMeasure μ_marg :=
    ProbabilityTheory.isProbabilityMeasure_convolvedGammaMeasure hα_pos hβ_pos hlam_pos hδ_lt
  have hκ_meas := measurable_csCondPrecPDF d m β₂
  have hfin : ∀ η₁ η₂ : ℝ,
      ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
        (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * η₁ / ((d : ℝ) - 1))
        (-η₁ / ((d : ℝ) - 1)) η₂ ≠ ⊤ := fun η₁ η₂ ↦ by
    rw [ProbabilityTheory.kummerBetaAffinePDF_def]; exact ENNReal.ofReal_ne_top
  have : ProbabilityTheory.IsSFiniteKernel (csCondPrecKernel d m β₂) := by
    rw [csCondPrecKernel_def]; exact ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ hfin
  have hjoint_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) := by
    rw [show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) =
        fun p ↦ ProbabilityTheory.convolvedGammaPDF
          ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
          ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) p.1 *
        ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
          (p.1 * (d : ℝ) * β₂ / ((d : ℝ) - 1)) ((d : ℝ) * p.1 / ((d : ℝ) - 1))
          (-p.1 / ((d : ℝ) - 1)) p.2 from
      funext fun p ↦ csPrecPriorPDF_eq_prod_marginal_cond hd hm hβ₁ hlow hhigh p.1 p.2]
    exact ((ProbabilityTheory.measurable_convolvedGammaPDF _ _ _ _).comp measurable_fst).mul
      hκ_meas
  ext s hs
  rw [csPrecPriorMeasure_eq_withDensity hd hm hβ₁ hlow hhigh,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hjoint_meas.indicator hs).aemeasurable,
    Measure.compProd_apply hs]
  let f_marg := ProbabilityTheory.convolvedGammaPDF
    ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
    ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1))
  have hf_marg_meas : Measurable f_marg :=
    ProbabilityTheory.measurable_convolvedGammaPDF _ _ _ _
  have hmarg_wd : μ_marg = volume.withDensity f_marg :=
    ProbabilityTheory.convolvedGammaMeasure_of_pos hα_pos hβ_pos hlam_pos hδ_lt
  change ∫⁻ η₁ : ℝ, ∫⁻ η₂ : ℝ, s.indicator
      (fun p ↦ ENNReal.ofReal (csPrecPriorPDFReal d m β₁ β₂ p.1 p.2)) (η₁, η₂) =
    ∫⁻ η₁ : ℝ, csCondPrecKernel d m β₂ η₁ (Prod.mk η₁ ⁻¹' s) ∂μ_marg
  have hker_meas : Measurable (fun η₁ : ℝ ↦ csCondPrecKernel d m β₂ η₁ (Prod.mk η₁ ⁻¹' s)) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs
  rw [hmarg_wd, MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hf_marg_meas hker_meas]
  refine lintegral_congr fun η₁ ↦ ?_
  have hκ1_meas : Measurable (ProbabilityTheory.kummerBetaAffinePDF ((m + 2) / 2)
      ((m * ((d : ℝ) - 1) + 2) / 2) (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1))
      ((d : ℝ) * η₁ / ((d : ℝ) - 1)) (-η₁ / ((d : ℝ) - 1))) :=
    hκ_meas.comp measurable_prodMk_left
  rw [Pi.mul_apply, csCondPrecKernel_def, ProbabilityTheory.Kernel.withDensity_apply' _ hκ_meas,
    ProbabilityTheory.Kernel.const_apply, ← lintegral_indicator (measurable_prodMk_left hs),
    ← lintegral_const_mul _ (hκ1_meas.indicator (measurable_prodMk_left hs))]
  refine lintegral_congr fun η₂ ↦ ?_
  by_cases hmem : (η₁, η₂) ∈ s
  · have hmem' : η₂ ∈ Prod.mk η₁ ⁻¹' s := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    exact csPrecPriorPDF_eq_prod_marginal_cond hd hm hβ₁ hlow hhigh η₁ η₂
  · have hmem' : η₂ ∉ Prod.mk η₁ ⁻¹' s := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem', mul_zero]

/-- **Pushforward law under `csLinTrans d` of independent Gamma variates**: if `Y₁` and `Y₂` are
independent with `Y₁ ~ Γ((m + 2)/2, β₁ + β₂)` and `Y₂ ~ Γ((m(d - 1) + 2)/2, β₁ - β₂/(d - 1))`,
then `csLinTrans d (Y₁, Y₂)` has law `csPrecPriorMeasure d m β₁ β₂`. -/
theorem hasLaw_csLinTrans_eq_csPrecPriorMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {m β₁ β₂ : ℝ} {Y₁ Y₂ : Ω → ℝ}
    (hIndep : ProbabilityTheory.IndepFun Y₁ Y₂ P)
    (hY₁ : ProbabilityTheory.HasLaw Y₁
      (ProbabilityTheory.gammaMeasure ((m + 2) / 2) (β₁ + β₂)) P)
    (hY₂ : ProbabilityTheory.HasLaw Y₂
      (ProbabilityTheory.gammaMeasure ((m * ((d : ℝ) - 1) + 2) / 2)
        (β₁ - β₂ / ((d : ℝ) - 1))) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ csLinTrans d (Y₁ ω, Y₂ ω))
      (csPrecPriorMeasure d m β₁ β₂) P := by
  have hprod : ProbabilityTheory.HasLaw (fun ω ↦ (Y₁ ω, Y₂ ω))
      ((ProbabilityTheory.gammaMeasure ((m + 2) / 2) (β₁ + β₂)).prod
        (ProbabilityTheory.gammaMeasure ((m * ((d : ℝ) - 1) + 2) / 2)
          (β₁ - β₂ / ((d : ℝ) - 1)))) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hY₁ hY₂).mp hIndep
  rw [csPrecPriorMeasure_def, csGammaLinearPriorMeasure_def]
  exact (ProbabilityTheory.hasLaw_map (measurable_csLinTrans d).aemeasurable).comp hprod

/-- **Theorem 3 (`\label{thm:distribution}`, Section 3.3 & Appendix C.4)**: complete joint,
marginal, conditional, MGF, and linear-Gamma pushforward characterization of the conjugate prior
`csPrecPriorMeasure d m β₁ β₂` for `2 ≤ d`, `0 < m`, `0 < β₁`, and `-β₁ < β₂ < (d - 1)β₁`. -/
theorem thm_distribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {d : ℕ} (hd : 2 ≤ d) {m β₁ β₂ : ℝ}
    (hm : 0 < m) (hβ₁ : 0 < β₁) (hlow : -β₁ < β₂) (hhigh : β₂ < ((d : ℝ) - 1) * β₁) :
    csPrecPriorMeasure d m β₁ β₂ =
      (ProbabilityTheory.convolvedGammaMeasure
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1))) ⊗ₘ
        (csCondPrecKernel d m β₂) ∧
    (csPrecPriorMeasure d m β₁ β₂).map Prod.fst =
      ProbabilityTheory.convolvedGammaMeasure
        ((m * ((d : ℝ) - 1) + 2) / 2) (β₁ - β₂ / ((d : ℝ) - 1))
        ((m + 2) / 2) (-((d : ℝ) * β₂) / ((d : ℝ) - 1)) ∧
    (∀ {η₁ : ℝ}, 0 < η₁ →
      csCondPrecKernel d m β₂ η₁ =
        ProbabilityTheory.kummerBetaAffineMeasure
          ((m + 2) / 2) ((m * ((d : ℝ) - 1) + 2) / 2)
          (η₁ * (d : ℝ) * β₂ / ((d : ℝ) - 1))
          ((d : ℝ) * η₁ / ((d : ℝ) - 1)) (-η₁ / ((d : ℝ) - 1))) ∧
    (∀ {t : ℝ}, t ∈ Set.Ioo (β₂ - ((d : ℝ) - 1) * β₁) (β₁ + β₂) →
      ProbabilityTheory.mgf Prod.snd (csPrecPriorMeasure d m β₁ β₂) t =
        ((β₁ + β₂) / (β₁ + β₂ - t)) ^ ((m + 2) / 2) *
          ((((d : ℝ) - 1) * β₁ - β₂) / (((d : ℝ) - 1) * β₁ - β₂ + t)) ^
            ((m * ((d : ℝ) - 1) + 2) / 2)) ∧
    (∀ {Y₁ Y₂ : Ω → ℝ},
      ProbabilityTheory.IndepFun Y₁ Y₂ P →
      ProbabilityTheory.HasLaw Y₁
        (ProbabilityTheory.gammaMeasure ((m + 2) / 2) (β₁ + β₂)) P →
      ProbabilityTheory.HasLaw Y₂
        (ProbabilityTheory.gammaMeasure ((m * ((d : ℝ) - 1) + 2) / 2)
          (β₁ - β₂ / ((d : ℝ) - 1))) P →
      ProbabilityTheory.HasLaw (fun ω ↦ csLinTrans d (Y₁ ω, Y₂ ω))
        (csPrecPriorMeasure d m β₁ β₂) P) :=
  ⟨csPrecPriorMeasure_eq_compProd hd hm hβ₁ hlow hhigh,
   csPrecPriorMeasure_map_fst hd hm hlow hhigh,
   fun hη₁ ↦ csCondPrecKernel_apply hd hm β₂ hη₁,
   fun ht ↦ mgf_snd_csPrecPriorMeasure hd hm hlow hhigh ht,
   fun hIndep hY₁ hY₂ ↦ hasLaw_csLinTrans_eq_csPrecPriorMeasure hIndep hY₁ hY₂⟩

end JointDistribution

end Papers.arxiv_2212_13612

end
