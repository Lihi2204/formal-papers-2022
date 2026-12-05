module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.UcylAErrata

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Section 3 Non-Dirac Fading Moment Errata (`arXiv:2202.10363v1`, `Content/CF.tex`)

This module formalizes concrete counterexamples showing that the closed-form `h > 0` characteristic
function formulas printed in Section 3 (`Content/CF.tex:40–64, 109–117, 151–156`) for general iid
fading (`\bar{β}^{2α}` outside and `\bar{β}^2` inside `P(-α, ...)` or `exp(...)`) fail whenever the
fading power law `μβ` is non-constant, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.twoPointFading`,
  `Papers.arxiv_2202_10363.isProbabilityMeasure_twoPointFading`,
  `Papers.arxiv_2202_10363.twoPointIntensity`,
  `Papers.arxiv_2202_10363.sigmaFinite_twoPointIntensity`,
  `Papers.arxiv_2202_10363.twoPointLaw`: two-point fading witness `(1/2) δ_1 + (1/2) δ_9`
  with `E[|β|] = 2 < √5 = (E[|β|²])^(1/2)` and its unit-density planar marked-PPP law.
- `Papers.arxiv_2202_10363.psiPointAntennaMoment`,
  `Papers.arxiv_2202_10363.erratum_nonDirac_fading_point_disproof`: shows that for
  `twoPointFading`, the signed-`ω` paper formula `eq:CFpoint_antenna_h>0` (`CF.tex:156`)
  converges to `exp(π(1 - 2/√5)) > 1` as `ω → 0⁺`, hence exceeds `1` and cannot be a probability
  characteristic function.
- `Papers.arxiv_2202_10363.pgUCASectoredMoment`,
  `Papers.arxiv_2202_10363.psiUCASectoredMoment`,
  `Papers.arxiv_2202_10363.erratum_nonDirac_fading_uca_sectored_disproof`: analogous `> 1`
  disproof for `eq:CFUCA_h>0` and `eq:PGUCASummation` (`CF.tex:109, 113`).
- `Papers.arxiv_2202_10363.pgUCAContinuumMoment`,
  `Papers.arxiv_2202_10363.psiUCAContinuumMoment`,
  `Papers.arxiv_2202_10363.erratum_nonDirac_fading_uca_continuum_disproof`: analogous `> 1`
  disproof for `eq:PGUCAAsymptotic` (`CF.tex:117`).
- `Papers.arxiv_2202_10363.pgUcylACellMoment`,
  `Papers.arxiv_2202_10363.psiUcylACellMoment`,
  `Papers.arxiv_2202_10363.erratum_nonDirac_fading_ucyla_cell_disproof`: disproof showing the
  paper's moment form of `eq:PgUcylA` (`CF.tex:44, 48`) converges to `exp(π(2/√5 - 1)) < 1` as
  `ω → 0⁺` and disagrees with `charFun (P.map I)`.
- `Papers.arxiv_2202_10363.erratum_nonDirac_fading_ucyla_continuum_disproof`: disproof showing
  `psiUcylAContinuum` with `βSq = E[|β|²] = 5` (`eq:PGUcylAAssymptotic`, `CF.tex:61`) strictly
  exceeds `‖charFun (P.map I) (1 / 4)‖` under `twoPointFading`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`: `eq:CFUcylA`, `eq:PgUcylA`, `eq:PGUcylAAssymptotic`, `eq:CFUCA_h>0`,
  `eq:PGUCASummation`, `eq:PGUCAAsymptotic`, `eq:CFpoint_antenna_h>0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-- Non-constant two-point fading power distribution `(1/2) δ_1 + (1/2) δ_9` used as a
counterexample to Section 3 `h > 0` moment formulas. -/
def twoPointFading : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 9

theorem twoPointFading_def :
    twoPointFading = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 9 := by
  rfl

/-- `twoPointFading` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointFading : IsProbabilityMeasure twoPointFading := by
  refine ⟨?_⟩
  rw [twoPointFading_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Intensity measure `planarMarkedIntensity 1 twoPointFading` for Section 3 non-constant fading
witnesses. -/
def twoPointIntensity : Measure (ℂ × ℝ) :=
  planarMarkedIntensity (1 : ℝ) twoPointFading

theorem twoPointIntensity_def :
    twoPointIntensity = planarMarkedIntensity (1 : ℝ) twoPointFading := by
  rfl

/-- `twoPointIntensity` is `σ`-finite. -/
theorem sigmaFinite_twoPointIntensity : SigmaFinite twoPointIntensity :=
  let _ : IsProbabilityMeasure twoPointFading := isProbabilityMeasure_twoPointFading
  sigmaFinite_planarMarkedIntensity 1 twoPointFading

/-- Canonical marked-PPP law with intensity `twoPointIntensity`. -/
def twoPointLaw : Measure (Measure (ℂ × ℝ)) :=
  let _ := sigmaFinite_twoPointIntensity
  twoPointIntensity.poissonLaw

theorem twoPointLaw_def :
    twoPointLaw =
      let _ := sigmaFinite_twoPointIntensity
      twoPointIntensity.poissonLaw := by
  rfl

private lemma isPoissonRandomMeasure_twoPointLaw :
    IsPoissonRandomMeasure twoPointLaw id twoPointIntensity := by
  let _ := sigmaFinite_twoPointIntensity
  exact isPoissonRandomMeasure_poissonLaw twoPointIntensity

private lemma ae_pos_twoPointFading : ∀ᵐ u ∂twoPointFading, 0 < u := by
  have hs : {a : ℝ | ¬ 0 < a} = (Ioi 0)ᶜ := rfl
  rw [ae_iff, hs, twoPointFading_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioi.compl,
    Measure.dirac_apply' _ measurableSet_Ioi.compl]
  simp [Set.indicator]

private lemma integrable_twoPointFading {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f twoPointFading := by
  rw [twoPointFading_def]
  exact ((integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (a := (9 : ℝ)) (by simp)).smul_measure (by simp))

private lemma integral_twoPointFading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ u : ℝ, f u ∂twoPointFading = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f 9 := by
  rw [twoPointFading_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hhalf]

private lemma twoPointFading_moments :
    (∫ u : ℝ, u ^ (1 / 2 : ℝ) ∂twoPointFading) = 2 ∧
      (∫ u : ℝ, u ∂twoPointFading) = 5 := by
  rw [integral_twoPointFading, integral_twoPointFading]
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 3 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · rw [Real.one_rpow, h9]
    norm_num
  · norm_num

/-- Paper's `eq:CFpoint_antenna_h>0` (`CF.tex:156`, with signed `ω`) placing `βAlphaMoment`
(`E[|β|^{2α}]`) outside and `βSqMean` (`E[|β|²]`) inside `P(-α, -j ω βSqMean / h^{2b})`. -/
def psiPointAntennaMoment (lam α b h βAlphaMoment βSqMean ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α * βAlphaMoment : ℝ) : ℂ) *
        regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
        ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiPointAntennaMoment_def (lam α b h βAlphaMoment βSqMean ω : ℝ) :
    psiPointAntennaMoment lam α b h βAlphaMoment βSqMean ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α * βAlphaMoment : ℝ) : ℂ) *
            regularizedLowerGamma (-α)
              (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
            ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Paper's `eq:PGUCASummation` (`CF.tex:113`, with signed `ω`) using `βAlphaMoment` outside and
`βSqMean` inside `P(-α, ...)`. -/
def pgUCASectoredMoment {K : ℕ} (α b h βAlphaMoment βSqMean : ℝ) (Gc : Fin K → ℝ)
    (ω : ℝ) : ℂ :=
  ((βAlphaMoment / K : ℝ) : ℂ) *
    ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
      regularizedLowerGamma (-α)
        (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
          (((h ^ 2) ^ b : ℝ) : ℂ))

theorem pgUCASectoredMoment_def {K : ℕ} (α b h βAlphaMoment βSqMean : ℝ) (Gc : Fin K → ℝ)
    (ω : ℝ) :
    pgUCASectoredMoment α b h βAlphaMoment βSqMean Gc ω =
      ((βAlphaMoment / K : ℝ) : ℂ) *
        ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) := by
  rfl

/-- Paper's `eq:CFUCA_h>0` (`CF.tex:109, 113`) using `pgUCASectoredMoment`. -/
def psiUCASectoredMoment {K : ℕ} (lam α b h βAlphaMoment βSqMean : ℝ) (Gc : Fin K → ℝ)
    (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        pgUCASectoredMoment α b h βAlphaMoment βSqMean Gc ω +
        ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiUCASectoredMoment_def {K : ℕ} (lam α b h βAlphaMoment βSqMean : ℝ) (Gc : Fin K → ℝ)
    (ω : ℝ) :
    psiUCASectoredMoment lam α b h βAlphaMoment βSqMean Gc ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            pgUCASectoredMoment α b h βAlphaMoment βSqMean Gc ω +
            ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Paper's `eq:PGUCAAsymptotic` (`CF.tex:117`, with signed `ω`) using `βAlphaMoment` outside and
`βSqMean` inside `P(-α, ...)`. -/
def pgUCAContinuumMoment (α b h βAlphaMoment βSqMean : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ((βAlphaMoment / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ φ in (-Real.pi)..Real.pi,
      ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
        regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ))

theorem pgUCAContinuumMoment_def (α b h βAlphaMoment βSqMean : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) :
    pgUCAContinuumMoment α b h βAlphaMoment βSqMean Gc ω =
      ((βAlphaMoment / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ φ in (-Real.pi)..Real.pi,
          ((|Gc φ| ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-α)
              (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gc φ ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)) := by
  rfl

/-- Paper's `eq:CFUCA_h>0` (`CF.tex:109, 117`) using `pgUCAContinuumMoment`. -/
def psiUCAContinuumMoment (lam α b h βAlphaMoment βSqMean : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp
      (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        pgUCAContinuumMoment α b h βAlphaMoment βSqMean Gc ω +
        ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiUCAContinuumMoment_def (lam α b h βAlphaMoment βSqMean : ℝ) (Gc : ℝ → ℝ) (ω : ℝ) :
    psiUCAContinuumMoment lam α b h βAlphaMoment βSqMean Gc ω =
      if ω = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            pgUCAContinuumMoment α b h βAlphaMoment βSqMean Gc ω +
            ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Paper's `eq:PgUcylA` (`CF.tex:48`, with signed `ω` and ring endpoints) placing
`βAlphaMoment` outside and `βSqMean` inside `P(-α, ...)`. -/
def pgUcylACellMoment {K M : ℕ} (α b h βAlphaMoment βSqMean : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  ((βAlphaMoment / K : ℝ) : ℂ) *
    ∑ k : Fin K, ∑ m : Fin M,
      ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
        (regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))

theorem pgUcylACellMoment_def {K M : ℕ} (α b h βAlphaMoment βSqMean : ℝ)
    (ρ : Fin (M + 1) → ℝ) (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    pgUcylACellMoment α b h βAlphaMoment βSqMean ρ Gcell ω =
      ((βAlphaMoment / K : ℝ) : ℂ) *
        ∑ k : Fin K, ∑ m : Fin M,
          ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
            (regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSqMean : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) := by
  rfl

/-- Paper's `eq:CFUcylA` (`CF.tex:44, 48`) using `pgUcylACellMoment`. -/
def psiUcylACellMoment {K M : ℕ} (lam α b h βAlphaMoment βSqMean : ℝ)
    (ρ : Fin (M + 1) → ℝ) (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylACellMoment α b h βAlphaMoment βSqMean ρ Gcell ω)

theorem psiUcylACellMoment_def {K M : ℕ} (lam α b h βAlphaMoment βSqMean : ℝ)
    (ρ : Fin (M + 1) → ℝ) (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    psiUcylACellMoment lam α b h βAlphaMoment βSqMean ρ Gcell ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylACellMoment α b h βAlphaMoment βSqMean ρ Gcell ω) := by
  rfl

/-- Erratum (`CF.tex:151, 156`, `eq:CFpoint_antenna_h>0`): under non-constant fading
`(1/2) δ_1 + (1/2) δ_9` (`E[|β|^{2α}] = 2 < √5 = E[|β|²]^α` at `α = 1/2`),
`‖psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω‖ → exp(π(1 - 2 / √5)) > 1` as `ω → 0⁺`, so the
paper's general-fading `h > 0` point-antenna formula exceeds `1` and cannot be any probability
characteristic function. -/
theorem erratum_nonDirac_fading_point_disproof :
    let P := twoPointLaw
    let I := losInterference id 2 1 (fun _ ↦ 1) ⊤
    (∫ u : ℝ, u ^ (1 / 2 : ℝ) ∂twoPointFading) = 2 ∧
      (∫ u : ℝ, u ∂twoPointFading) = 5 ∧
      Tendsto (fun ω ↦ ‖psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω‖)
        (𝓝[>] 0) (𝓝 (Real.exp (Real.pi * (1 - 2 / Real.sqrt 5)))) ∧
      1 < Real.exp (Real.pi * (1 - 2 / Real.sqrt 5)) ∧
      (∃ ω > 0, 1 < ‖psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω‖) ∧
      (∃ ω > 0, psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω ≠
        MeasureTheory.charFun (P.map I) ω) ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω := by
  intro P I
  obtain ⟨hm_half, hm_one⟩ := twoPointFading_moments
  let Z : ℝ → ℂ := fun ω ↦
    -((Real.pi / cAlpha (2 : ℝ)⁻¹ * |ω| ^ (2 : ℝ)⁻¹ * (5 : ℝ) ^ (2 : ℝ)⁻¹ *
        |(1 : ℝ)| ^ (2 * (2 : ℝ)⁻¹) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (2 : ℝ)⁻¹ / 2) : ℂ)) *
      regularizedLowerGamma (-((2 : ℝ)⁻¹ : ℂ))
        (-Complex.I * (ω : ℂ) * (5 : ℂ) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) /
          ((((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ (2 : ℝ) : ℝ) : ℂ))
  have hZ := tendsto_re_scaled_regularizedLowerGamma_zero_right (b := 2) (h := 1) (βSq := 5)
    (g := 1) (by norm_num) one_ne_zero (by norm_num) one_ne_zero 0
  have h5_pos : 0 < (5 : ℝ) ^ (2 : ℝ)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have h5_sqrt : (5 : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt 5 := by rw [Real.sqrt_eq_rpow]; norm_num
  have h_norm : ∀ ω : ℝ, 0 < ω →
      ‖psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω‖ =
        Real.exp ((2 / Real.sqrt 5) * (Z ω).re + Real.pi) := by
    intro ω hω
    rw [psiPointAntennaMoment_def, ite_eq_right hω.ne', Complex.norm_exp]
    congr 1
    have hexp :
        -((Real.pi * 1 / cAlpha (1 / 2) * |ω| ^ (1 / 2 : ℝ) * 2 : ℝ) : ℂ) *
            regularizedLowerGamma (-(1 / 2 : ℝ))
              (-Complex.I * (ω : ℂ) * ((5 : ℝ) : ℂ) / (((1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) +
            ((Real.pi * 1 * 1 ^ 2 : ℝ) : ℂ) =
          (((2 / Real.sqrt 5 : ℝ) : ℂ) * Z ω + (Real.pi : ℂ)) := by
      have hreg :
          regularizedLowerGamma (-(1 / 2 : ℝ))
              (-Complex.I * (ω : ℂ) * ((5 : ℝ) : ℂ) / (((1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) =
            regularizedLowerGamma (-((2 : ℝ)⁻¹ : ℂ))
              (-Complex.I * (ω : ℂ) * (5 : ℂ) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) /
                ((((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) := by
        congr 1
        · push_cast; norm_num
        · norm_num [Real.one_rpow]
      have h1_rpow : |(1 : ℝ)| ^ (2 * (2 : ℝ)⁻¹) = 1 := by simp
      dsimp only [Z]
      rw [hreg, ← h5_sqrt, h1_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      push_cast
      have h5_ne : (((5 : ℝ) ^ (2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h5_pos.ne'
      field_simp [h5_ne]
    rw [hexp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have h_re_lim : Tendsto (fun ω : ℝ ↦ (2 / Real.sqrt 5) * (Z ω).re + Real.pi) (𝓝[>] 0)
      (𝓝 (Real.pi * (1 - 2 / Real.sqrt 5))) := by
    have ht := (hZ.const_mul (2 / Real.sqrt 5)).add_const Real.pi
    convert ht using 2
    ring
  have h_lim : Tendsto (fun ω ↦ ‖psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω‖)
      (𝓝[>] 0) (𝓝 (Real.exp (Real.pi * (1 - 2 / Real.sqrt 5)))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp h_re_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact (h_norm ω hω).symm
  have h_sqrt5 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_frac_lt : 2 / Real.sqrt 5 < 1 := (div_lt_one (by positivity)).mpr h_sqrt5
  have h_one_lt : 1 < Real.exp (Real.pi * (1 - 2 / Real.sqrt 5)) :=
    Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos (sub_pos.mpr h_frac_lt))
  obtain ⟨ω, hω_gt1, hω_pos⟩ :=
    ((h_lim.eventually (Ioi_mem_nhds h_one_lt)).and self_mem_nhdsWithin).exists
  have hP := isPoissonRandomMeasure_twoPointLaw
  let _ := hP.isProbabilityMeasure
  have h_ne_char : psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω ≠
      MeasureTheory.charFun (P.map I) ω := by
    intro heq
    have hle := MeasureTheory.norm_charFun_le_one (μ := P.map I) ω
    rw [← heq] at hle
    exact not_lt_of_ge hle hω_gt1
  have h_no_prob : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t, MeasureTheory.charFun μ t = psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 t := by
    rintro ⟨μ, _, hμ⟩
    have hle := MeasureTheory.norm_charFun_le_one (μ := μ) ω
    rw [hμ ω] at hle
    exact not_lt_of_ge hle hω_gt1
  exact ⟨hm_half, hm_one, h_lim, h_one_lt, ⟨ω, hω_pos, hω_gt1⟩, ⟨ω, hω_pos, h_ne_char⟩, h_no_prob⟩

/-- Erratum (`CF.tex:109, 113, 151`, `eq:CFUCA_h>0`, `eq:PGUCASummation`): specializing
`psiUCASectoredMoment` to `K = 1, Gc ≡ 1` recovers `psiPointAntennaMoment`, so the paper's
general-fading sectored UCA formula also exceeds `1` and cannot be a probability characteristic
function under `(1/2) δ_1 + (1/2) δ_9`. -/
theorem erratum_nonDirac_fading_uca_sectored_disproof :
    let Gc : Fin 1 → ℝ := fun _ ↦ 1
    let P := twoPointLaw
    let I := losInterference id 2 1 (sectorArrayGain Gc) ⊤
    (∃ ω > 0, 1 < ‖psiUCASectoredMoment 1 (1 / 2) 2 1 2 5 Gc ω‖) ∧
      (∃ ω > 0, psiUCASectoredMoment 1 (1 / 2) 2 1 2 5 Gc ω ≠
        MeasureTheory.charFun (P.map I) ω) ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiUCASectoredMoment 1 (1 / 2) 2 1 2 5 Gc ω := by
  intro Gc P I
  have heq : ∀ ω : ℝ, psiUCASectoredMoment 1 (1 / 2) 2 1 2 5 Gc ω =
      psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω := by
    intro ω
    rw [psiUCASectoredMoment_def, psiPointAntennaMoment_def]
    split_ifs
    · rfl
    · rw [pgUCASectoredMoment_def]
      simp [Gc]
      congr 1
      ring
  obtain ⟨_, _, _, _, ⟨ω, hω_pos, hω_gt⟩, _, hno⟩ := erratum_nonDirac_fading_point_disproof
  have hP := isPoissonRandomMeasure_twoPointLaw
  let _ := hP.isProbabilityMeasure
  have h_gt' : 1 < ‖psiUCASectoredMoment 1 (1 / 2) 2 1 2 5 Gc ω‖ := by
    rw [heq ω]
    exact hω_gt
  have h_ne : psiUCASectoredMoment 1 (1 / 2) 2 1 2 5 Gc ω ≠ MeasureTheory.charFun (P.map I) ω := by
    intro h
    have hle := MeasureTheory.norm_charFun_le_one (μ := P.map I) ω
    rw [← h] at hle
    exact not_lt_of_ge hle h_gt'
  refine ⟨⟨ω, hω_pos, h_gt'⟩, ⟨ω, hω_pos, h_ne⟩, ?_⟩
  rintro ⟨μ, hprob, hμ⟩
  exact hno ⟨μ, hprob, fun t ↦ (hμ t).trans (heq t)⟩

/-- Erratum (`CF.tex:109, 117, 151`, `eq:PGUCAAsymptotic`): specializing
`psiUCAContinuumMoment` to `Gc ≡ 1` recovers `psiPointAntennaMoment`, so the paper's
general-fading continuum UCA formula also exceeds `1` and cannot be a probability characteristic
function under `(1/2) δ_1 + (1/2) δ_9`. -/
theorem erratum_nonDirac_fading_uca_continuum_disproof :
    let Gc : ℝ → ℝ := fun _ ↦ 1
    let P := twoPointLaw
    let I := losInterference id 2 1 (azimuthArrayGain Gc) ⊤
    (∃ ω > 0, 1 < ‖psiUCAContinuumMoment 1 (1 / 2) 2 1 2 5 Gc ω‖) ∧
      (∃ ω > 0, psiUCAContinuumMoment 1 (1 / 2) 2 1 2 5 Gc ω ≠
        MeasureTheory.charFun (P.map I) ω) ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiUCAContinuumMoment 1 (1 / 2) 2 1 2 5 Gc ω := by
  intro Gc P I
  have heq : ∀ ω : ℝ, psiUCAContinuumMoment 1 (1 / 2) 2 1 2 5 Gc ω =
      psiPointAntennaMoment 1 (1 / 2) 2 1 2 5 ω := by
    intro ω
    rw [psiUCAContinuumMoment_def, psiPointAntennaMoment_def]
    split_ifs
    · rfl
    · rw [pgUCAContinuumMoment_def]
      simp only [Gc, abs_one, one_pow, Real.one_rpow, Complex.ofReal_one, mul_one,
        intervalIntegral.integral_const, Complex.real_smul, sub_neg_eq_add, ← two_mul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      congr 1
      push_cast
      field_simp [hpi]
  obtain ⟨_, _, _, _, ⟨ω, hω_pos, hω_gt⟩, _, hno⟩ := erratum_nonDirac_fading_point_disproof
  have hP := isPoissonRandomMeasure_twoPointLaw
  let _ := hP.isProbabilityMeasure
  have h_gt' : 1 < ‖psiUCAContinuumMoment 1 (1 / 2) 2 1 2 5 Gc ω‖ := by
    rw [heq ω]
    exact hω_gt
  have h_ne : psiUCAContinuumMoment 1 (1 / 2) 2 1 2 5 Gc ω ≠
      MeasureTheory.charFun (P.map I) ω := by
    intro h
    have hle := MeasureTheory.norm_charFun_le_one (μ := P.map I) ω
    rw [← h] at hle
    exact not_lt_of_ge hle h_gt'
  refine ⟨⟨ω, hω_pos, h_gt'⟩, ⟨ω, hω_pos, h_ne⟩, ?_⟩
  rintro ⟨μ, hprob, hμ⟩
  exact hno ⟨μ, hprob, fun t ↦ (hμ t).trans (heq t)⟩

/-- Erratum (`CF.tex:44, 48, 50, 53`, `eq:CFUcylA`, `eq:PgUcylA`): under non-constant fading
`(1/2) δ_1 + (1/2) δ_9` (`E[|β|^{2α}] = 2`, `E[|β|²] = 5`), `‖psiUcylACellMoment 1 (1/2) 2 1 2 5
![0, 1] Gcell ω‖ → exp(π(2 / √5 - 1)) < 1` as `ω → 0⁺`, contradicting `charFun μ 0 = 1` and
disagreeing with `charFun (P.map I)`. -/
theorem erratum_nonDirac_fading_ucyla_cell_disproof :
    let ρ : Fin 2 → ℝ := ![0, 1]
    let Gcell : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let P := twoPointLaw
    let I := losInterference id 2 1 (cellGridGain ρ Gcell) (ENNReal.ofReal (ρ (Fin.last 1)))
    Tendsto (fun ω ↦ ‖psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω‖)
        (𝓝[>] 0) (𝓝 (Real.exp (Real.pi * (2 / Real.sqrt 5 - 1)))) ∧
      Real.exp (Real.pi * (2 / Real.sqrt 5 - 1)) < 1 ∧
      (∃ ω > 0, psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω ≠
        MeasureTheory.charFun (P.map I) ω) ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω := by
  intro ρ Gcell P I
  let Z : ℝ → ℝ → ℂ := fun r ω ↦
    -((Real.pi / cAlpha (2 : ℝ)⁻¹ * |ω| ^ (2 : ℝ)⁻¹ * (5 : ℝ) ^ (2 : ℝ)⁻¹ *
        |(1 : ℝ)| ^ (2 * (2 : ℝ)⁻¹) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (2 : ℝ)⁻¹ / 2) : ℂ)) *
      regularizedLowerGamma (-((2 : ℝ)⁻¹ : ℂ))
        (-Complex.I * (ω : ℂ) * (5 : ℂ) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) /
          ((((1 : ℝ) ^ 2 + r ^ 2) ^ (2 : ℝ) : ℝ) : ℂ))
  have hZ : ∀ r : ℝ, Tendsto (fun ω ↦ (Z r ω).re) (𝓝[>] 0) (𝓝 (-Real.pi * (1 ^ 2 + r ^ 2))) :=
    fun r ↦ tendsto_re_scaled_regularizedLowerGamma_zero_right (b := 2) (h := 1) (βSq := 5)
      (g := 1) (by norm_num) one_ne_zero (by norm_num) one_ne_zero r
  have h5_pos : 0 < (5 : ℝ) ^ (2 : ℝ)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have h5_sqrt : (5 : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt 5 := by rw [Real.sqrt_eq_rpow]; norm_num
  have h_norm : ∀ ω : ℝ, 0 < ω →
      ‖psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω‖ =
        Real.exp (-Real.pi + (2 / Real.sqrt 5) * ((Z 0 ω).re - (Z 1 ω).re)) := by
    intro ω hω
    rw [psiUcylACellMoment_def, ite_eq_right hω.ne', ← Complex.exp_add, Complex.norm_exp]
    congr 1
    have hexp :
        -((Real.pi * 1 * (ρ (Fin.last 1)) ^ 2 : ℝ) : ℂ) +
            -((Real.pi * 1 / cAlpha (1 / 2) * |ω| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) *
                (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
              pgUcylACellMoment (1 / 2) 2 1 2 5 ρ Gcell ω =
          -(Real.pi : ℂ) + ((2 / Real.sqrt 5 : ℝ) : ℂ) * (Z 0 ω - Z 1 ω) := by
      have hreg : ∀ r : ℝ,
          regularizedLowerGamma (-(1 / 2 : ℝ))
              (-Complex.I * (ω : ℂ) * ((5 : ℝ) : ℂ) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) /
                (((1 ^ 2 + r ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) =
            regularizedLowerGamma (-((2 : ℝ)⁻¹ : ℂ))
              (-Complex.I * (ω : ℂ) * (5 : ℂ) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) /
                ((((1 : ℝ) ^ 2 + r ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)) := by
        intro r
        congr 1
        push_cast; norm_num
      rw [pgUcylACellMoment_def]
      have hlast : ρ (Fin.last 1) = 1 := rfl
      have hr0 : ρ 0 = 0 := rfl
      have hr1 : ρ 1 = 1 := rfl
      have hb2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      have hc0 : (0 : Fin 1).castSucc = 0 := rfl
      have hs0 : (0 : Fin 1).succ = 1 := rfl
      have hg0 : Gcell 0 0 = 1 := rfl
      rw [hlast, Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp only [Z]
      rw [hc0, hs0, hr0, hr1, hg0, hreg 0, hreg 1]
      simp only [Nat.cast_one, div_one, abs_one, Real.one_rpow, one_pow, mul_one, one_mul,
        Complex.ofReal_one, ← h5_sqrt, hb2]
      push_cast
      have h5_ne : (((5 : ℝ) ^ (2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h5_pos.ne'
      field_simp [h5_ne]
      ring
    rw [hexp]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have h_re_lim : Tendsto (fun ω : ℝ ↦ -Real.pi + (2 / Real.sqrt 5) * ((Z 0 ω).re - (Z 1 ω).re))
      (𝓝[>] 0) (𝓝 (Real.pi * (2 / Real.sqrt 5 - 1))) := by
    have ht := (tendsto_const_nhds (x := -Real.pi)).add
      (((hZ 0).sub (hZ 1)).const_mul (2 / Real.sqrt 5))
    convert ht using 2
    ring
  have h_lim : Tendsto (fun ω ↦ ‖psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω‖)
      (𝓝[>] 0) (𝓝 (Real.exp (Real.pi * (2 / Real.sqrt 5 - 1)))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp h_re_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact (h_norm ω hω).symm
  have h_sqrt5 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_frac_lt : 2 / Real.sqrt 5 < 1 := (div_lt_one (by positivity)).mpr h_sqrt5
  have hlt1 : Real.exp (Real.pi * (2 / Real.sqrt 5 - 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr h_frac_lt))
  have h_no_prob : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t, MeasureTheory.charFun μ t = psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell t := by
    rintro ⟨μ, hμ_prob, hμ⟩
    have h0 : MeasureTheory.charFun μ 0 = 1 := by
      rw [MeasureTheory.charFun_zero, measureReal_def, measure_univ, ENNReal.toReal_one,
        Complex.ofReal_one]
    have h_cf_lim : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun μ ω‖) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun ω : ℝ ↦ ‖MeasureTheory.charFun μ ω‖) :=
        continuous_norm.comp MeasureTheory.continuous_charFun
      have ht :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [h0] using ht
    have h_cf_eq : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun μ ω‖) (𝓝[>] 0)
        (𝓝 (Real.exp (Real.pi * (2 / Real.sqrt 5 - 1)))) :=
      h_lim.congr (fun ω ↦ by rw [hμ ω])
    exact hlt1.ne (tendsto_nhds_unique h_cf_eq h_cf_lim)
  have hP := isPoissonRandomMeasure_twoPointLaw
  let _ := hP.isProbabilityMeasure
  have hI_meas : Measurable I :=
    measurable_losInterference hP.measurable 2 1 (measurable_cellGridGain ρ Gcell) _
  have h_cf_lim : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun (P.map I) ω‖) (𝓝[>] 0) (𝓝 1) := by
    have h0 : MeasureTheory.charFun (P.map I) 0 = 1 := by
      rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply hI_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ, ENNReal.toReal_one, Complex.ofReal_one]
    have hcont : Continuous (fun ω : ℝ ↦ ‖MeasureTheory.charFun (P.map I) ω‖) :=
      continuous_norm.comp MeasureTheory.continuous_charFun
    have ht :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [h0] using ht
  let mid : ℝ := (Real.exp (Real.pi * (2 / Real.sqrt 5 - 1)) + 1) / 2
  have h_ev_lt : ∀ᶠ ω in 𝓝[>] 0, ‖psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω‖ < mid :=
    h_lim.eventually (Iio_mem_nhds (by dsimp only [mid]; linarith))
  have h_ev_gt : ∀ᶠ ω in 𝓝[>] 0, mid < ‖MeasureTheory.charFun (P.map I) ω‖ :=
    h_cf_lim.eventually (Ioi_mem_nhds (by dsimp only [mid]; linarith))
  obtain ⟨ω, ⟨h1, _⟩, hω_pos⟩ := ((h_ev_lt.and h_ev_gt).and self_mem_nhdsWithin).exists
  have h_ne_char : psiUcylACellMoment 1 (1 / 2) 2 1 2 5 ρ Gcell ω ≠
      MeasureTheory.charFun (P.map I) ω := by
    intro heq
    rw [heq] at h1
    linarith
  exact ⟨h_lim, hlt1, ⟨ω, hω_pos, h_ne_char⟩, h_no_prob⟩

/-- Erratum (`CF.tex:44, 53, 61, 64`, `eq:PGUcylAAssymptotic`): replacing random fading
`μβ = (1/2) δ_1 + (1/2) δ_9` by its mean `E[|β|²] = 5` inside `psiUcylAContinuum` yields
`‖charFun (P.map I) (1 / 4)‖ < ‖psiUcylAContinuum 1 (1 / 2) 2 1 5 1 (fun _ ↦ 1) (1 / 4)‖`. -/
theorem erratum_nonDirac_fading_ucyla_continuum_disproof :
    let G : ℂ → ℝ := fun _ ↦ 1
    let P := twoPointLaw
    let I := losInterference id 2 1 G (ENNReal.ofReal 1)
    ‖MeasureTheory.charFun (P.map I) (1 / 4)‖ <
        ‖psiUcylAContinuum 1 (1 / 2) 2 1 5 1 G (1 / 4)‖ ∧
      psiUcylAContinuum 1 (1 / 2) 2 1 5 1 G (1 / 4) ≠
        MeasureTheory.charFun (P.map I) (1 / 4) := by
  intro G P I
  let _ : IsProbabilityMeasure twoPointFading := isProbabilityMeasure_twoPointFading
  have hP := isPoissonRandomMeasure_twoPointLaw
  let _ := hP.isProbabilityMeasure
  have hμβ_nn : ∀ᵐ u ∂twoPointFading, 0 ≤ u := ae_pos_twoPointFading.mono fun _ h ↦ h.le
  have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ (2 : ℝ)⁻¹) twoPointFading :=
    integrable_twoPointFading _
  have hcf_two := charFun_losInterference_disk_eq_charFun_fading (h := 1) zero_le_one
    (by norm_num : (1 : ℝ) < 2) zero_le_one hμβ_nn hint_β (G := G) measurable_const (MG := 1)
    (fun _ ↦ by norm_num) (by simpa [twoPointIntensity_def] using hP) (1 / 4)
  let Λ5 := planarMarkedIntensity (1 : ℝ) (Measure.dirac (5 : ℝ))
  let _ : SigmaFinite Λ5 := sigmaFinite_planarMarkedIntensity 1 (Measure.dirac (5 : ℝ))
  let P5 := Λ5.poissonLaw
  let I5 := losInterference id 2 1 G (ENNReal.ofReal 1)
  have hP5 : IsPoissonRandomMeasure P5 id Λ5 := isPoissonRandomMeasure_poissonLaw Λ5
  let _ := hP5.isProbabilityMeasure
  have h5_nn : ∀ᵐ u ∂(Measure.dirac (5 : ℝ)), 0 ≤ u := by
    rw [ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))]
    norm_num
  have hint_5 : Integrable (fun u : ℝ ↦ (max u 0) ^ (2 : ℝ)⁻¹) (Measure.dirac (5 : ℝ)) :=
    integrable_dirac (by simp)
  have hcf5_psi := charFun_losInterference_disk_eq_psiUcylAContinuum (h := 1) zero_le_one
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 5) zero_le_one (G := G) measurable_const
    (MG := 1) (fun _ ↦ by norm_num) hP5 (1 / 4)
  have hcf5_fad := charFun_losInterference_disk_eq_charFun_fading (h := 1) zero_le_one
    (by norm_num : (1 : ℝ) < 2) zero_le_one h5_nn hint_5 (G := G) measurable_const (MG := 1)
    (fun _ ↦ by norm_num) hP5 (1 / 4)
  have h_norm_two : ‖MeasureTheory.charFun (P.map I) (1 / 4)‖ =
      Real.exp (-Real.pi + 2 * Real.pi *
        ∫ r in (0 : ℝ)..1, r * (1 / 2 * Real.cos ((1 / 4) / (r ^ 2 + 1) ^ 2) +
          1 / 2 * Real.cos (9 * ((1 / 4) / (r ^ 2 + 1) ^ 2)))) := by
    rw [hcf_two, ← Complex.exp_add, Complex.norm_exp]
    congr 1
    have h_in : ∀ r : ℝ,
        (r : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
          MeasureTheory.charFun twoPointFading
            ((1 / 4) * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ 2)) =
          ((2 * Real.pi : ℝ) : ℂ) *
            ((r : ℂ) *
              MeasureTheory.charFun twoPointFading ((1 / 4) / (r ^ 2 + 1) ^ 2)) := fun r ↦ by
      simp only [G, one_pow, mul_one, intervalIntegral.integral_const, Complex.real_smul, sub_zero]
      push_cast
      ring
    have h_cf_val : ∀ t : ℝ, MeasureTheory.charFun twoPointFading t =
        ((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) +
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (((9 * t : ℝ) : ℂ) * Complex.I) := fun t ↦ by
      rw [MeasureTheory.charFun_apply_real, integral_twoPointFading]
      have h9t : ((9 * t : ℝ) : ℂ) * Complex.I = (t : ℂ) * ((9 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      simp only [Complex.real_smul, Complex.ofReal_one, mul_one, h9t]
    have h_re_split :
        ((1 : ℝ) : ℂ) * (∫ r in (0 : ℝ)..1,
          (r : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
            MeasureTheory.charFun twoPointFading
              ((1 / 4) * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ)))) =
          ((2 * Real.pi : ℝ) : ℂ) * ∫ r in (0 : ℝ)..1,
            (r : ℂ) * (((1 / 2 : ℝ) : ℂ) *
                Complex.exp ((((1 / 4) / (r ^ 2 + 1) ^ 2 : ℝ) : ℂ) * Complex.I) +
              ((1 / 2 : ℝ) : ℂ) *
                Complex.exp ((((9 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I)) := by
      have hrw : (fun r : ℝ ↦ (r : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
          MeasureTheory.charFun twoPointFading
            ((1 / 4) * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ)))) =
          fun r : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * (((1 / 2 : ℝ) : ℂ) *
              Complex.exp ((((1 / 4) / (r ^ 2 + 1) ^ 2 : ℝ) : ℂ) * Complex.I) +
            ((1 / 2 : ℝ) : ℂ) *
              Complex.exp ((((9 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I))) := by
        ext r
        have h := h_in r
        rw [show (1 ^ 2 : ℝ) = 1 by norm_num, Real.rpow_two]
        rw [show (1 ^ 2 : ℝ) = 1 by norm_num] at h
        rw [h, h_cf_val]
      rw [hrw, intervalIntegral.integral_const_mul, Complex.ofReal_one, one_mul]
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, h_re_split, Complex.re_ofReal_mul,
      ← Complex.reCLM_apply]
    have hint_c : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) * (((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((((1 / 4) / (r ^ 2 + 1) ^ 2 : ℝ) : ℂ) * Complex.I) +
        ((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((((9 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I)))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn ?_
      refine ContinuousOn.add ?_ ?_
      · refine ContinuousOn.mul continuousOn_const (ContinuousOn.cexp (ContinuousOn.mul ?_
          continuousOn_const))
        exact Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.div continuousOn_const (by fun_prop) fun r _ ↦ by positivity)
          (Set.mapsTo_univ _ _)
      · refine ContinuousOn.mul continuousOn_const (ContinuousOn.cexp (ContinuousOn.mul ?_
          continuousOn_const))
        exact Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.mul continuousOn_const
            (ContinuousOn.div continuousOn_const (by fun_prop) fun r _ ↦ by positivity))
          (Set.mapsTo_univ _ _)
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint_c]
    have h_re_eq : (fun r : ℝ ↦ Complex.reCLM ((r : ℂ) * (((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((((1 / 4) / (r ^ 2 + 1) ^ 2 : ℝ) : ℂ) * Complex.I) +
        ((1 / 2 : ℝ) : ℂ) *
          Complex.exp ((((9 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I)))) =
        fun r : ℝ ↦ r * (1 / 2 * Real.cos ((1 / 4) / (r ^ 2 + 1) ^ 2) +
          1 / 2 * Real.cos (9 * ((1 / 4) / (r ^ 2 + 1) ^ 2))) := by
      ext r
      rw [Complex.reCLM_apply, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [h_re_eq]
    ring
  have h_norm_five : ‖psiUcylAContinuum 1 (1 / 2) 2 1 5 1 G (1 / 4)‖ =
      Real.exp (-Real.pi + 2 * Real.pi *
        ∫ r in (0 : ℝ)..1, r * Real.cos (5 * ((1 / 4) / (r ^ 2 + 1) ^ 2))) := by
    have heq5 : psiUcylAContinuum 1 (1 / 2) 2 1 5 1 G (1 / 4) =
        MeasureTheory.charFun (P5.map I5) (1 / 4) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact hcf5_psi.symm
    rw [heq5, hcf5_fad, ← Complex.exp_add, Complex.norm_exp]
    congr 1
    have h_re_split :
        ((1 : ℝ) : ℂ) * (∫ r in (0 : ℝ)..1,
          (r : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
            MeasureTheory.charFun (Measure.dirac (5 : ℝ))
              ((1 / 4) * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ)))) =
          ((2 * Real.pi : ℝ) : ℂ) * ∫ r in (0 : ℝ)..1,
            (r : ℂ) * Complex.exp ((((5 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I) := by
      have hdirac : ∀ t : ℝ, MeasureTheory.charFun (Measure.dirac (5 : ℝ)) t =
          Complex.exp (((5 * t : ℝ) : ℂ) * Complex.I) := fun t ↦ by
        rw [MeasureTheory.charFun_dirac]
        simp [mul_comm]
      have hrw : (fun r : ℝ ↦ (r : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
          MeasureTheory.charFun (Measure.dirac (5 : ℝ))
            ((1 / 4) * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ)))) =
          fun r : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
            ((r : ℂ) * Complex.exp ((((5 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) *
              Complex.I)) := by
        ext r
        simp only [G, one_pow, mul_one, hdirac, intervalIntegral.integral_const,
          Complex.real_smul, sub_zero]
        rw [Real.rpow_two]
        ring
      rw [hrw, intervalIntegral.integral_const_mul, Complex.ofReal_one, one_mul]
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, h_re_split, Complex.re_ofReal_mul,
      ← Complex.reCLM_apply]
    have hint_c : IntervalIntegrable (fun r : ℝ ↦
        (r : ℂ) * Complex.exp ((((5 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn
        (ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const))
      exact Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.div continuousOn_const (by fun_prop) fun r _ ↦ by positivity))
        (Set.mapsTo_univ _ _)
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint_c]
    have h_re_eq : (fun r : ℝ ↦ Complex.reCLM
        ((r : ℂ) * Complex.exp ((((5 * ((1 / 4) / (r ^ 2 + 1) ^ 2) : ℝ) : ℂ)) * Complex.I))) =
        fun r : ℝ ↦ r * Real.cos (5 * ((1 / 4) / (r ^ 2 + 1) ^ 2)) := by
      ext r
      rw [Complex.reCLM_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [h_re_eq]
    ring
  have hcont_lhs : ContinuousOn (fun r : ℝ ↦
      r * (1 / 2 * Real.cos ((1 / 4) / (r ^ 2 + 1) ^ 2) +
        1 / 2 * Real.cos (9 * ((1 / 4) / (r ^ 2 + 1) ^ 2)))) (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_id (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        (ContinuousOn.div continuousOn_const (by fun_prop) fun r _ ↦ by positivity))
    · exact continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.div continuousOn_const (by fun_prop) fun r _ ↦ by positivity)))
  have hcont_rhs : ContinuousOn (fun r : ℝ ↦
      r * Real.cos (5 * ((1 / 4) / (r ^ 2 + 1) ^ 2))) (Icc 0 1) :=
    ContinuousOn.mul continuousOn_id (Real.continuous_cos.comp_continuousOn
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun r _ ↦ by positivity)))
  have hint_lhs : IntervalIntegrable (fun r : ℝ ↦
      r * (1 / 2 * Real.cos ((1 / 4) / (r ^ 2 + 1) ^ 2) +
        1 / 2 * Real.cos (9 * ((1 / 4) / (r ^ 2 + 1) ^ 2)))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦
      r * Real.cos (5 * ((1 / 4) / (r ^ 2 + 1) ^ 2))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]
  have h_int_lt :
      (∫ r in (0 : ℝ)..1, r * (1 / 2 * Real.cos ((1 / 4) / (r ^ 2 + 1) ^ 2) +
        1 / 2 * Real.cos (9 * ((1 / 4) / (r ^ 2 + 1) ^ 2)))) <
        ∫ r in (0 : ℝ)..1, r * Real.cos (5 * ((1 / 4) / (r ^ 2 + 1) ^ 2)) := by
    have hdiff_pos : 0 < ∫ r in (0 : ℝ)..1,
        (r * Real.cos (5 * ((1 / 4) / (r ^ 2 + 1) ^ 2)) -
          r * (1 / 2 * Real.cos ((1 / 4) / (r ^ 2 + 1) ^ 2) +
            1 / 2 * Real.cos (9 * ((1 / 4) / (r ^ 2 + 1) ^ 2)))) := by
      refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
      · exact hcont_rhs.sub hcont_lhs
      · intro r hr
        have hθ_bd : 1 / 16 ≤ (1 / 4 : ℝ) / (r ^ 2 + 1) ^ 2 ∧
            (1 / 4 : ℝ) / (r ^ 2 + 1) ^ 2 ≤ 1 / 4 := by
          have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
          have h1 : 1 ≤ (r ^ 2 + 1) ^ 2 := by nlinarith [hr.1, hr2]
          have h2 : (r ^ 2 + 1) ^ 2 ≤ 4 := by nlinarith [hr2]
          constructor
          · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        set θ := (1 / 4 : ℝ) / (r ^ 2 + 1) ^ 2
        have hcos_id : 1 / 2 * Real.cos θ + 1 / 2 * Real.cos (9 * θ) =
            Real.cos (5 * θ) * Real.cos (4 * θ) := by
          have h1 : Real.cos θ = Real.cos (5 * θ - 4 * θ) := by congr 1; ring
          have h2 : Real.cos (9 * θ) = Real.cos (5 * θ + 4 * θ) := by congr 1; ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]
          ring
        have hcos5_nn : 0 ≤ Real.cos (5 * θ) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hθ_bd.1, Real.pi_pos], by linarith [hθ_bd.2, Real.pi_gt_three]⟩
        have hcos4_le : Real.cos (4 * θ) ≤ 1 := Real.cos_le_one _
        rw [hcos_id]
        have hmul : 0 ≤ r * (Real.cos (5 * θ) * (1 - Real.cos (4 * θ))) :=
          mul_nonneg hr.1.le (mul_nonneg hcos5_nn (sub_nonneg.mpr hcos4_le))
        linarith
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        set θ := (1 / 4 : ℝ) / ((1 / 2 : ℝ) ^ 2 + 1) ^ 2
        have hθ_lo : 1 / 16 ≤ θ := by
          dsimp only [θ]; norm_num
        have hθ_hi : θ ≤ 1 / 4 := by
          dsimp only [θ]; norm_num
        have hcos_id : 1 / 2 * Real.cos θ + 1 / 2 * Real.cos (9 * θ) =
            Real.cos (5 * θ) * Real.cos (4 * θ) := by
          have h1 : Real.cos θ = Real.cos (5 * θ - 4 * θ) := by congr 1; ring
          have h2 : Real.cos (9 * θ) = Real.cos (5 * θ + 4 * θ) := by congr 1; ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]
          ring
        have hcos5_pos : 0 < Real.cos (5 * θ) :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hθ_lo, Real.pi_pos], by linarith [hθ_hi, Real.pi_gt_three]⟩
        have hcos4_lt : Real.cos (4 * θ) < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨by dsimp only [θ]; norm_num,
              by dsimp only [θ]; linarith [Real.pi_gt_three]⟩
            (by dsimp only [θ]; norm_num)
        rw [hcos_id]
        have hmul : 0 < 1 / 2 * (Real.cos (5 * θ) * (1 - Real.cos (4 * θ))) :=
          mul_pos (by norm_num) (mul_pos hcos5_pos (sub_pos.mpr hcos4_lt))
        linarith
    rw [intervalIntegral.integral_sub hint_rhs hint_lhs] at hdiff_pos
    linarith
  have hlt : ‖MeasureTheory.charFun (P.map I) (1 / 4)‖ <
      ‖psiUcylAContinuum 1 (1 / 2) 2 1 5 1 G (1 / 4)‖ := by
    rw [h_norm_two, h_norm_five, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  exact ⟨hlt, fun h ↦ hlt.ne' (congrArg norm h)⟩

end Papers.arxiv_2202_10363
