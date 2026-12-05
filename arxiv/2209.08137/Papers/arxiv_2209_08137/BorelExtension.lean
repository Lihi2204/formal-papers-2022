module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08137.Basic
public import Papers.arxiv_2209_08137.Concave

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extension to Bounded Borel Functions and Non-Uniqueness

This module formalizes Section 6 of Freddy Delbaen's *"Monetary Utility Functions on $C_b(X)$
Spaces"* (`arXiv:2209.08137`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_08137.borelExtendEReal` and `Papers.arxiv_2209_08137.borelExtend`:
  variational extension $\tilde{u}(f) = \inf_{\mu \in \mathcal{P}(X)} (\int f\,d\mu + c(\mu))$
  of a Fatou concave monetary utility function $u : C_b(X) \to \mathbb{R}$ on a Polish space $X$
  to bounded Borel measurable functions.
- `Papers.arxiv_2209_08137.borelExtend_coe_bcf`, `Papers.arxiv_2209_08137.borelExtend_concave`,
  `Papers.arxiv_2209_08137.borelExtend_nonneg_of_nonneg`,
  `Papers.arxiv_2209_08137.borelExtend_translate`,
  `Papers.arxiv_2209_08137.borelExtend_monotone`, and
  `Papers.arxiv_2209_08137.borelExtend_fatou`: agreement of $\tilde{u}$ with $u$ on $C_b(X)$,
  concavity, monotonicity, cash additivity, and the Fatou property on bounded Borel functions.
- `Papers.arxiv_2209_08137.infUtilityI01`, `Papers.arxiv_2209_08137.meagreEssInfI01`,
  `Papers.arxiv_2209_08137.infUtilityI01_eq_meagreEssInfI01_of_continuous`, and
  `Papers.arxiv_2209_08137.infUtilityI01_irrationalIndicatorI01_ne_meagreEssInfI01`:
  non-uniqueness of the Fatou extension on $[0, 1]$ via the pointwise infimum and meagre
  essential infimum, which agree on $C([0, 1], \mathbb{R})$ and differ on $\mathbf{1}_{[0,1]
  \setminus \mathbb{Q}}$.

## Source correspondence

- Section 6, Properties (1)–(3) (`main.tex`, lines 339–346):
  `borelExtendEReal`, `borelExtend`, `borelExtend_coe_ereal`, `borelExtend_coe_bcf`,
  `conjugatePenaltyCb_convex`, `borelExtend_concave`, `borelExtend_nonneg_of_nonneg`,
  `borelExtend_translate`, `borelExtend_monotone`, and `borelExtend_fatou`.
- Section 6, Counterexample (`main.tex`, lines 347–352):
  `I01`, `infUtilityI01`, `meagreEssInfI01`, `infUtilityBcfI01`, `meagreEssInfBcfI01`,
  `isCoherentMonetaryUtility_infUtilityBcfI01`, `hasFatouProperty_infUtilityBcfI01`,
  `isCoherentMonetaryUtility_meagreEssInfBcfI01`, `hasFatouProperty_meagreEssInfBcfI01`,
  `infUtilityI01_eq_meagreEssInfI01_of_continuous`, `infUtilityI01_eq_meagreEssInfI01_of_bcf`,
  `irrationalIndicatorI01`, `measurable_irrationalIndicatorI01`, `bdd_irrationalIndicatorI01`,
  `infUtilityI01_irrationalIndicatorI01`, `meagreEssInfI01_irrationalIndicatorI01`, and
  `infUtilityI01_irrationalIndicatorI01_ne_meagreEssInfI01`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_08137

section BorelExtension

/-- The extended-real variational extension of a utility functional `u : (X →ᵇ ℝ) → ℝ` to
functions `f : X → ℝ`, defined via the conjugate penalty `conjugatePenaltyCb u` over all Borel
probability measures on `X`. -/
@[expose] def borelExtendEReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (f : X → ℝ) : EReal :=
  ⨅ μ : ProbabilityMeasure X,
    ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal)

/-- Unfolding lemma for `borelExtendEReal`. -/
theorem borelExtendEReal_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (f : X → ℝ) :
    borelExtendEReal u f =
      ⨅ μ : ProbabilityMeasure X,
        ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) :=
  rfl

/-- The real-valued variational extension of a utility functional `u : (X →ᵇ ℝ) → ℝ` to
functions `f : X → ℝ`. -/
@[expose] def borelExtend {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (f : X → ℝ) : ℝ :=
  (borelExtendEReal u f).toReal

/-- Unfolding lemma for `borelExtend`. -/
theorem borelExtend_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (f : X → ℝ) :
    borelExtend u f = (borelExtendEReal u f).toReal :=
  rfl

private theorem integrable_of_measurable_of_bdd {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {f : X → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f (μ : Measure X) :=
  Integrable.of_bound hf_meas.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private theorem abs_integral_le_of_bdd {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {M : ℝ} {f : X → ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, M ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const M)
          (ae_of_all _ hM)
    _ = M := by simp

/-- For every bounded Borel measurable function `f : X → ℝ` on a Polish space `X` and every
Fatou concave monetary utility `u : (X →ᵇ ℝ) → ℝ`, `borelExtendEReal u f` is finite and equals
`(borelExtend u f : EReal)`. -/
theorem borelExtend_coe_ereal
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : X → ℝ} (_hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ((borelExtend u f : ℝ) : EReal) = borelExtendEReal u f := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hne_bot : borelExtendEReal u f ≠ ⊥ := by
    have hlow : ((-M : ℝ) : EReal) ≤ borelExtendEReal u f := by
      refine le_iInf fun μ ↦ ?_
      have hint : ((-M : ℝ) : EReal) ≤ ((∫ x, f x ∂μ : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (abs_le.mp (abs_integral_le_of_bdd μ hM)).1
      calc
        ((-M : ℝ) : EReal) = ((-M : ℝ) : EReal) + 0 := (add_zero _).symm
        _ ≤ ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) :=
            add_le_add hint (EReal.coe_ennreal_nonneg _)
    intro hbot
    rw [hbot] at hlow
    exact not_le_of_gt (EReal.bot_lt_coe (-M)) hlow
  have hne_top : borelExtendEReal u f ≠ ⊤ := by
    obtain ⟨μ₀, hμ₀⟩ := exists_prob_finite_conjugatePenaltyCb hu hfatou
    have hlt : borelExtendEReal u f < ⊤ := by
      refine lt_of_le_of_lt (iInf_le _ μ₀) ?_
      rw [← EReal.coe_ennreal_toReal hμ₀, ← EReal.coe_add]
      exact EReal.coe_lt_top _
    exact hlt.ne
  exact EReal.coe_toReal hne_top hne_bot

/-- Upper bound on `borelExtend u f` from any probability measure `μ` with finite conjugate
penalty. -/
theorem borelExtend_le_integral_add
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    {μ : ProbabilityMeasure X} (hc : conjugatePenaltyCb u μ ≠ ⊤) :
    borelExtend u f ≤ ∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal := by
  refine EReal.coe_le_coe_iff.mp ?_
  rw [borelExtend_coe_ereal hu hfatou hf_meas hf_bdd, EReal.coe_add, EReal.coe_ennreal_toReal hc]
  exact iInf_le _ μ

/-- Existence of an `ε`-optimal Borel probability measure with finite conjugate penalty for any
bounded Borel measurable function `f`. -/
theorem exists_prob_penalty_lt_add_borel
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ProbabilityMeasure X, conjugatePenaltyCb u μ ≠ ⊤ ∧
      ∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal < borelExtend u f + ε := by
  have hltE : borelExtendEReal u f < ((borelExtend u f + ε : ℝ) : EReal) := by
    rw [← borelExtend_coe_ereal hu hfatou hf_meas hf_bdd]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
  obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp hltE
  have hc : conjugatePenaltyCb u μ ≠ ⊤ := by
    intro htop
    simp [htop] at hμ
  rw [← EReal.coe_ennreal_toReal hc, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hμ
  exact ⟨μ, hc, hμ⟩

/-- `borelExtend u` agrees with `u` on every bounded continuous function `f : X →ᵇ ℝ`. -/
theorem borelExtend_coe_bcf
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    (f : X →ᵇ ℝ) :
    borelExtend u f = u f := by
  have hrep := (fenchel_moreau_concave_monetary_polish hu hfatou f).1
  rw [borelExtend_def, borelExtendEReal_def, ← hrep]
  rfl

/-- Convexity of the conjugate penalty `conjugatePenaltyCb u` under convex combinations of
probability measures. -/
theorem conjugatePenaltyCb_convex
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (u : (X →ᵇ ℝ) → ℝ) (μ₁ μ₂ : ProbabilityMeasure X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ μ : ProbabilityMeasure X,
      (μ : Measure X) =
        ENNReal.ofReal a • (μ₁ : Measure X) + ENNReal.ofReal b • (μ₂ : Measure X) ∧
      conjugatePenaltyCb u μ ≤
        ENNReal.ofReal a * conjugatePenaltyCb u μ₁ +
          ENNReal.ofReal b * conjugatePenaltyCb u μ₂ := by
  let m : Measure X := ENNReal.ofReal a • (μ₁ : Measure X) + ENNReal.ofReal b • (μ₂ : Measure X)
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  let μ : ProbabilityMeasure X := ⟨m, hm_prob⟩
  refine ⟨μ, rfl, iSup₂_le fun f hf ↦ ?_⟩
  have hf_int₁ : Integrable (fun x ↦ -f x) (μ₁ : Measure X) :=
    Integrable.of_bound (-f).continuous.aestronglyMeasurable ‖-f‖
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using (-f).norm_coe_le_norm x)
  have hf_int₂ : Integrable (fun x ↦ -f x) (μ₂ : Measure X) :=
    Integrable.of_bound (-f).continuous.aestronglyMeasurable ‖-f‖
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using (-f).norm_coe_le_norm x)
  have hint_eq : ∫ x, (-f x) ∂μ = a * ∫ x, (-f x) ∂μ₁ + b * ∫ x, (-f x) ∂μ₂ := by
    change ∫ x, (-f x) ∂m = _
    rw [integral_add_measure (hf_int₁.smul_measure ENNReal.ofReal_ne_top)
      (hf_int₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  calc
    ENNReal.ofReal (∫ x, (-f x) ∂μ)
        = ENNReal.ofReal (a * ∫ x, (-f x) ∂μ₁ + b * ∫ x, (-f x) ∂μ₂) := by rw [hint_eq]
    _ ≤ ENNReal.ofReal (a * ∫ x, (-f x) ∂μ₁) + ENNReal.ofReal (b * ∫ x, (-f x) ∂μ₂) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal a * ENNReal.ofReal (∫ x, (-f x) ∂μ₁) +
          ENNReal.ofReal b * ENNReal.ofReal (∫ x, (-f x) ∂μ₂) := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ ≤ ENNReal.ofReal a * conjugatePenaltyCb u μ₁ +
          ENNReal.ofReal b * conjugatePenaltyCb u μ₂ := by
        gcongr
        · exact le_iSup₂ (f := fun g _ ↦ ENNReal.ofReal (∫ x, (-g x) ∂μ₁)) f hf
        · exact le_iSup₂ (f := fun g _ ↦ ENNReal.ofReal (∫ x, (-g x) ∂μ₂)) f hf

/-- `borelExtend u` is concave on bounded Borel measurable functions. -/
theorem borelExtend_concave
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * borelExtend u f + b * borelExtend u g ≤ borelExtend u (a • f + b • g) := by
  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have hcomb_meas : Measurable (a • f + b • g) :=
    (hf_meas.const_smul a).add (hg_meas.const_smul b)
  have hcomb_bdd : ∃ M : ℝ, ∀ x, |(a • f + b • g) x| ≤ M := by
    refine ⟨a * Mf + b * Mg, fun x ↦ ?_⟩
    calc
      |(a • f + b • g) x| = |a * f x + b * g x| := rfl
      _ ≤ |a * f x| + |b * g x| := abs_add_le _ _
      _ = a * |f x| + b * |g x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * Mf + b * Mg := by
          gcongr
          · exact hMf x
          · exact hMg x
  refine EReal.coe_le_coe_iff.mp ?_
  rw [borelExtend_coe_ereal hu hfatou hcomb_meas hcomb_bdd]
  refine le_iInf fun μ ↦ ?_
  by_cases hc : conjugatePenaltyCb u μ = ⊤
  · simp [hc]
  · rw [← EReal.coe_ennreal_toReal hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hf_int := integrable_of_measurable_of_bdd μ hf_meas hMf
    have hg_int := integrable_of_measurable_of_bdd μ hg_meas hMg
    have hint : ∫ x, (a • f + b • g) x ∂μ = a * ∫ x, f x ∂μ + b * ∫ x, g x ∂μ := by
      have heq_fun : (fun x ↦ (a • f + b • g) x) = (fun x ↦ a * f x + b * g x) := rfl
      rw [heq_fun, integral_add (hf_int.const_mul a) (hg_int.const_mul b),
        integral_const_mul, integral_const_mul]
    have h1 := borelExtend_le_integral_add hu hfatou hf_meas ⟨Mf, hMf⟩ hc
    have h2 := borelExtend_le_integral_add hu hfatou hg_meas ⟨Mg, hMg⟩ hc
    have h1' : a * borelExtend u f ≤ a * (∫ x, f x ∂μ + (conjugatePenaltyCb u μ).toReal) :=
      mul_le_mul_of_nonneg_left h1 ha
    have h2' : b * borelExtend u g ≤ b * (∫ x, g x ∂μ + (conjugatePenaltyCb u μ).toReal) :=
      mul_le_mul_of_nonneg_left h2 hb
    have hpen : (a + b) * (conjugatePenaltyCb u μ).toReal = (conjugatePenaltyCb u μ).toReal := by
      rw [hab, one_mul]
    linarith

/-- `borelExtend u` is nonnegative on nonnegative bounded Borel measurable functions. -/
theorem borelExtend_nonneg_of_nonneg
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hf_nonneg : 0 ≤ f) :
    0 ≤ borelExtend u f := by
  refine EReal.coe_le_coe_iff.mp ?_
  rw [borelExtend_coe_ereal hu hfatou hf_meas hf_bdd]
  refine le_iInf fun μ ↦ ?_
  have hint : ((0 : ℝ) : EReal) ≤ ((∫ x, f x ∂μ : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (integral_nonneg hf_nonneg)
  calc
    ((0 : ℝ) : EReal) = ((0 : ℝ) : EReal) + 0 := (add_zero _).symm
    _ ≤ ((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) :=
        add_le_add hint (EReal.coe_ennreal_nonneg _)

/-- `borelExtend u` is cash-additive on bounded Borel measurable functions. -/
theorem borelExtend_translate
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (a : ℝ) :
    borelExtend u (fun x ↦ f x + a) = borelExtend u f + a := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hfa_meas : Measurable (fun x ↦ f x + a) := hf_meas.add measurable_const
  have hfa_bdd : ∃ M' : ℝ, ∀ x, |f x + a| ≤ M' :=
    ⟨M + |a|, fun x ↦ by linarith [abs_add_le (f x) a, hM x]⟩
  have hE : borelExtendEReal u (fun x ↦ f x + a) = borelExtendEReal u f + (a : EReal) := by
    have hterm : ∀ μ : ProbabilityMeasure X,
        ((∫ x, (f x + a) ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal) =
          (((∫ x, f x ∂μ : ℝ) : EReal) + (conjugatePenaltyCb u μ : EReal)) + (a : EReal) := by
      intro μ
      have hint : ∫ x, (f x + a) ∂μ = (∫ x, f x ∂μ) + a := by
        rw [integral_add (integrable_of_measurable_of_bdd μ hf_meas hM) (integrable_const a)]
        simp
      rw [hint, EReal.coe_add, add_right_comm]
    refine le_antisymm ?_ ?_
    · have hsub : borelExtendEReal u (fun x ↦ f x + a) + ((-a : ℝ) : EReal) ≤
          borelExtendEReal u f := by
        refine le_iInf fun μ ↦ ?_
        have hle := iInf_le
          (fun ν : ProbabilityMeasure X ↦
            ((∫ x, (f x + a) ∂ν : ℝ) : EReal) + (conjugatePenaltyCb u ν : EReal)) μ
        rw [hterm μ] at hle
        have hle' := add_le_add_left hle ((-a : ℝ) : EReal)
        rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hle'
      have hadd := add_le_add_left hsub (a : EReal)
      rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
    · refine le_iInf fun μ ↦ ?_
      have hle := add_le_add_left
        (iInf_le (fun ν : ProbabilityMeasure X ↦
          ((∫ x, f x ∂ν : ℝ) : EReal) + (conjugatePenaltyCb u ν : EReal)) μ) (a : EReal)
      rwa [← hterm μ] at hle
  refine EReal.coe_eq_coe_iff.mp ?_
  rw [borelExtend_coe_ereal hu hfatou hfa_meas hfa_bdd, hE, EReal.coe_add,
    borelExtend_coe_ereal hu hfatou hf_meas ⟨M, hM⟩]

/-- `borelExtend u` is monotone on bounded Borel measurable functions. -/
theorem borelExtend_monotone
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (hfg : f ≤ g) :
    borelExtend u f ≤ borelExtend u g := by
  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg⟩ := hg_bdd
  refine EReal.coe_le_coe_iff.mp ?_
  rw [borelExtend_coe_ereal hu hfatou hf_meas ⟨Mf, hMf⟩,
    borelExtend_coe_ereal hu hfatou hg_meas ⟨Mg, hMg⟩]
  refine le_iInf fun μ ↦ ?_
  have hint : ((∫ x, f x ∂μ : ℝ) : EReal) ≤ ((∫ x, g x ∂μ : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr
      (integral_mono (integrable_of_measurable_of_bdd μ hf_meas hMf)
        (integrable_of_measurable_of_bdd μ hg_meas hMg) hfg)
  exact iInf_le_of_le μ (add_le_add hint le_rfl)

/-- `borelExtend u` satisfies the Fatou property along uniformly bounded downward-converging
sequences of Borel measurable functions. -/
theorem borelExtend_fatou
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : (X →ᵇ ℝ) → ℝ} (hu : IsConcaveMonetaryUtility u) (hfatou : HasFatouProperty u)
    {f : ℕ → X → ℝ} {f₀ : X → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hf₀_meas : Measurable f₀)
    (hf_bdd : ∃ M : ℝ, ∀ n x, |f n x| ≤ M)
    (hant : Antitone f)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    Filter.Tendsto (fun n ↦ borelExtend u (f n)) Filter.atTop (nhds (borelExtend u f₀)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf₀_bdd : ∃ M₀ : ℝ, ∀ x, |f₀ x| ≤ M₀ := by
    refine ⟨M, fun x ↦ ?_⟩
    exact le_of_tendsto' ((continuous_abs.tendsto (f₀ x)).comp (htend x)) fun n ↦ hM n x
  have hf₀_le : ∀ n : ℕ, f₀ ≤ f n := fun n x ↦
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun _ hnm ↦ hant hnm x⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨μ, hc, hμ⟩ :=
    exists_prob_penalty_lt_add_borel hu hfatou hf₀_meas hf₀_bdd (half_pos hε)
  have hint_tend : Filter.Tendsto (fun n ↦ ∫ x, f n x ∂μ) Filter.atTop (nhds (∫ x, f₀ x ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM n x)
      (ae_of_all _ htend)
  have hshift_tend : Filter.Tendsto (fun n ↦ ∫ x, f n x ∂μ + (conjugatePenaltyCb u μ).toReal)
      Filter.atTop (nhds (∫ x, f₀ x ∂μ + (conjugatePenaltyCb u μ).toReal)) :=
    hint_tend.add tendsto_const_nhds
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hshift_tend
    ((borelExtend u f₀ + ε / 2) - (∫ x, f₀ x ∂μ + (conjugatePenaltyCb u μ).toReal))
    (sub_pos.mpr hμ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : borelExtend u f₀ ≤ borelExtend u (f n) :=
    borelExtend_monotone hu hfatou hf₀_meas hf₀_bdd (hf_meas n) ⟨M, hM n⟩ (hf₀_le n)
  have hdist_int := hN n hn
  rw [Real.dist_eq, abs_lt] at hdist_int
  have hhigh : borelExtend u (f n) < borelExtend u f₀ + ε := by
    calc
      borelExtend u (f n) ≤ ∫ x, f n x ∂μ + (conjugatePenaltyCb u μ).toReal :=
        borelExtend_le_integral_add hu hfatou (hf_meas n) ⟨M, hM n⟩ hc
      _ < borelExtend u f₀ + ε / 2 := by linarith [hdist_int.2]
      _ < borelExtend u f₀ + ε := by linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end BorelExtension

section NonUniquenessCounterexample

/-- The unit interval `[0, 1]` as a compact Polish subspace of `ℝ`. -/
abbrev I01 : Type := Set.Icc (0 : ℝ) 1

/-- The pointwise infimum functional `u₁(f) = inf_{x ∈ [0, 1]} f(x)`. -/
@[expose] def infUtilityI01 (f : I01 → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Unfolding lemma for `infUtilityI01`. -/
theorem infUtilityI01_def (f : I01 → ℝ) :
    infUtilityI01 f = sInf (Set.range f) :=
  rfl

/-- The meagre essential infimum functional
`u₂(f) = sup {a ∈ ℝ | {x ∈ [0, 1] | f(x) ≤ a} is meagre}`. -/
@[expose] def meagreEssInfI01 (f : I01 → ℝ) : ℝ :=
  sSup {a : ℝ | IsMeagre {x : I01 | f x ≤ a}}

/-- Unfolding lemma for `meagreEssInfI01`. -/
theorem meagreEssInfI01_def (f : I01 → ℝ) :
    meagreEssInfI01 f = sSup {a : ℝ | IsMeagre {x : I01 | f x ≤ a}} :=
  rfl

private theorem bddBelow_range_of_bdd {α : Type*} {f : α → ℝ} (hf : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    BddBelow (Set.range f) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨-M, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hM x)).1⟩

/-- Pointwise upper bound `infUtilityI01 f ≤ f x` for any function bounded below on `[0, 1]`. -/
theorem infUtilityI01_le {f : I01 → ℝ} (hf : BddBelow (Set.range f)) (x : I01) :
    infUtilityI01 f ≤ f x :=
  csInf_le hf ⟨x, rfl⟩

/-- Lower bound characterization for `infUtilityI01`. -/
theorem le_infUtilityI01 {f : I01 → ℝ} {a : ℝ} (ha : ∀ x : I01, a ≤ f x) :
    a ≤ infUtilityI01 f :=
  le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact ha x)

/-- `infUtilityI01` is nonnegative on nonnegative functions. -/
theorem infUtilityI01_nonneg_of_nonneg {f : I01 → ℝ} (hf : 0 ≤ f) :
    0 ≤ infUtilityI01 f :=
  le_infUtilityI01 hf

/-- `infUtilityI01` is monotone on functions bounded below. -/
theorem infUtilityI01_monotone {f g : I01 → ℝ} (hf : BddBelow (Set.range f)) (hfg : f ≤ g) :
    infUtilityI01 f ≤ infUtilityI01 g :=
  le_infUtilityI01 fun x ↦ (infUtilityI01_le hf x).trans (hfg x)

/-- `infUtilityI01` is concave on functions bounded below. -/
theorem infUtilityI01_concave {f g : I01 → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * infUtilityI01 f + b * infUtilityI01 g ≤ infUtilityI01 (a • f + b • g) := by
  refine le_infUtilityI01 fun x ↦ ?_
  calc
    a * infUtilityI01 f + b * infUtilityI01 g ≤ a * f x + b * g x := by
      gcongr
      · exact infUtilityI01_le hf x
      · exact infUtilityI01_le hg x
    _ = (a • f + b • g) x := rfl

/-- `infUtilityI01` is positively homogeneous on functions bounded below. -/
theorem infUtilityI01_posHom {f : I01 → ℝ} (hf : BddBelow (Set.range f))
    {c : ℝ} (hc : 0 ≤ c) :
    infUtilityI01 (c • f) = c * infUtilityI01 f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul ℝ f, zero_mul]
    refine le_antisymm (infUtilityI01_le ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) (le_infUtilityI01 fun _ ↦ le_rfl)
  · refine le_antisymm ?_
      (le_infUtilityI01 fun x ↦ mul_le_mul_of_nonneg_left (infUtilityI01_le hf x) hc)
    have hcf_bdd : BddBelow (Set.range (c • f)) := by
      obtain ⟨m, hm⟩ := hf
      refine ⟨c * m, by rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨x, rfl⟩) hc⟩
    have hdiv : c⁻¹ * infUtilityI01 (c • f) ≤ infUtilityI01 f := by
      refine le_infUtilityI01 fun x ↦ ?_
      have hx := mul_le_mul_of_nonneg_left (infUtilityI01_le hcf_bdd x) (inv_nonneg.mpr hc)
      simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hx
    have hmul := mul_le_mul_of_nonneg_left hdiv hc
    rwa [mul_inv_cancel_left₀ hc_pos.ne'] at hmul

/-- `infUtilityI01` is cash-additive on functions bounded below. -/
theorem infUtilityI01_translate {f : I01 → ℝ} (hf : BddBelow (Set.range f)) (a : ℝ) :
    infUtilityI01 (fun x ↦ f x + a) = infUtilityI01 f + a := by
  refine le_antisymm ?_ (le_infUtilityI01 fun x ↦ add_le_add_left (infUtilityI01_le hf x) a)
  have hfa_bdd : BddBelow (Set.range (fun x ↦ f x + a)) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨m + a, by rintro _ ⟨x, rfl⟩; exact add_le_add_left (hm ⟨x, rfl⟩) a⟩
  have hsub : infUtilityI01 (fun x ↦ f x + a) - a ≤ infUtilityI01 f :=
    le_infUtilityI01 fun x ↦ by linarith [infUtilityI01_le hfa_bdd x]
  linarith

/-- `infUtilityI01` satisfies the Fatou property on uniformly bounded downward-converging
sequences on `[0, 1]`. -/
theorem infUtilityI01_fatou {f : ℕ → I01 → ℝ} {f₀ : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ n x, |f n x| ≤ M)
    (hant : Antitone f)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    Filter.Tendsto (fun n ↦ infUtilityI01 (f n)) Filter.atTop (nhds (infUtilityI01 f₀)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf₀_bdd : BddBelow (Set.range f₀) :=
    bddBelow_range_of_bdd ⟨M, fun x ↦
      le_of_tendsto' ((continuous_abs.tendsto (f₀ x)).comp (htend x)) fun n ↦ hM n x⟩
  have hf₀_le : ∀ n : ℕ, f₀ ≤ f n := fun n x ↦
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun _ hnm ↦ hant hnm x⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : infUtilityI01 f₀ < infUtilityI01 f₀ + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := (csInf_lt_iff hf₀_bdd (Set.range_nonempty f₀)).mp hlt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend x₀) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : infUtilityI01 f₀ ≤ infUtilityI01 (f n) :=
    infUtilityI01_monotone hf₀_bdd (hf₀_le n)
  have hfn_bdd : BddBelow (Set.range (f n)) := bddBelow_range_of_bdd ⟨M, hM n⟩
  have hdist := hN n hn
  rw [Real.dist_eq, abs_lt] at hdist
  have hhigh : infUtilityI01 (f n) < infUtilityI01 f₀ + ε := by
    calc
      infUtilityI01 (f n) ≤ f n x₀ := infUtilityI01_le hfn_bdd x₀
      _ < f₀ x₀ + ε / 2 := by linarith [hdist.2]
      _ < infUtilityI01 f₀ + ε := by linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem meagreEssInfI01_set_nonempty_bddAbove {f : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    {a : ℝ | IsMeagre {x : I01 | f x ≤ a}}.Nonempty ∧
      BddAbove {a : ℝ | IsMeagre {x : I01 | f x ≤ a}} := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine ⟨⟨-M - 1, ?_⟩, ⟨M, ?_⟩⟩
  · change IsMeagre {x : I01 | f x ≤ -M - 1}
    have hemp : {x : I01 | f x ≤ -M - 1} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [(abs_le.mp (hM x)).1]
    rw [hemp]
    exact IsMeagre.empty
  · intro a ha
    change IsMeagre {x : I01 | f x ≤ a} at ha
    by_contra hnot_le
    push Not at hnot_le
    have huniv : {x : I01 | f x ≤ a} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [(abs_le.mp (hM x)).2]
    rw [huniv] at ha
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty ha

/-- Every level `a < meagreEssInfI01 f` has meagre sublevel set `{x : I01 | f x ≤ a}`. -/
theorem isMeagre_sublevel_of_lt_meagreEssInfI01 {f : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) {a : ℝ} (ha : a < meagreEssInfI01 f) :
    IsMeagre {x : I01 | f x ≤ a} := by
  obtain ⟨hne, hbdd⟩ := meagreEssInfI01_set_nonempty_bddAbove hf_bdd
  obtain ⟨b, hb, hab⟩ := (lt_csSup_iff hbdd hne).mp ha
  exact hb.mono fun x hx ↦ hx.trans hab.le

/-- Every level `a > meagreEssInfI01 f` has non-meagre sublevel set `{x : I01 | f x ≤ a}`. -/
theorem not_isMeagre_sublevel_of_meagreEssInfI01_lt {f : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) {a : ℝ} (ha : meagreEssInfI01 f < a) :
    ¬IsMeagre {x : I01 | f x ≤ a} := by
  intro hma
  exact not_le_of_gt ha (le_csSup (meagreEssInfI01_set_nonempty_bddAbove hf_bdd).2 hma)

/-- `meagreEssInfI01` is nonnegative on nonnegative bounded functions on `[0, 1]`. -/
theorem meagreEssInfI01_nonneg_of_nonneg {f : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hf_nonneg : 0 ≤ f) :
    0 ≤ meagreEssInfI01 f := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hemp : {x : I01 | f x ≤ -ε} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hx0 : 0 ≤ f x := hf_nonneg x
    linarith
  have hm : IsMeagre {x : I01 | f x ≤ -ε} := by
    rw [hemp]
    exact IsMeagre.empty
  have hle := le_csSup (meagreEssInfI01_set_nonempty_bddAbove hf_bdd).2 hm
  rw [← meagreEssInfI01_def] at hle
  linarith

/-- `meagreEssInfI01` is monotone on bounded functions on `[0, 1]`. -/
theorem meagreEssInfI01_monotone {f g : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (hfg : f ≤ g) :
    meagreEssInfI01 f ≤ meagreEssInfI01 g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hm_f : IsMeagre {x : I01 | f x ≤ meagreEssInfI01 f - ε} :=
    isMeagre_sublevel_of_lt_meagreEssInfI01 hf_bdd (sub_lt_self _ hε)
  have hm_g : IsMeagre {x : I01 | g x ≤ meagreEssInfI01 f - ε} :=
    hm_f.mono fun x hx ↦ (hfg x).trans hx
  have hle := le_csSup (meagreEssInfI01_set_nonempty_bddAbove hg_bdd).2 hm_g
  rw [← meagreEssInfI01_def] at hle
  linarith

/-- `meagreEssInfI01` is concave on bounded functions on `[0, 1]`. -/
theorem meagreEssInfI01_concave {f g : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * meagreEssInfI01 f + b * meagreEssInfI01 g ≤ meagreEssInfI01 (a • f + b • g) := by
  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have hcomb_bdd : ∃ M : ℝ, ∀ x, |(a • f + b • g) x| ≤ M := by
    refine ⟨a * Mf + b * Mg, fun x ↦ ?_⟩
    calc
      |(a • f + b • g) x| = |a * f x + b * g x| := rfl
      _ ≤ |a * f x| + |b * g x| := abs_add_le _ _
      _ = a * |f x| + b * |g x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * Mf + b * Mg := by
          gcongr
          · exact hMf x
          · exact hMg x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (a + b + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδ_bound : (a + b) * δ < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hm_f : IsMeagre {x : I01 | f x ≤ meagreEssInfI01 f - δ} :=
    isMeagre_sublevel_of_lt_meagreEssInfI01 ⟨Mf, hMf⟩ (sub_lt_self _ hδ_pos)
  have hm_g : IsMeagre {x : I01 | g x ≤ meagreEssInfI01 g - δ} :=
    isMeagre_sublevel_of_lt_meagreEssInfI01 ⟨Mg, hMg⟩ (sub_lt_self _ hδ_pos)
  have hsub :
      {x : I01 | (a • f + b • g) x ≤ a * meagreEssInfI01 f + b * meagreEssInfI01 g - ε} ⊆
        {x : I01 | f x ≤ meagreEssInfI01 f - δ} ∪ {x : I01 | g x ≤ meagreEssInfI01 g - δ} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_union] at hx ⊢
    by_contra hneither
    push Not at hneither
    have h1 : a * (meagreEssInfI01 f - δ) ≤ a * f x :=
      mul_le_mul_of_nonneg_left hneither.1.le ha
    have h2 : b * (meagreEssInfI01 g - δ) ≤ b * g x :=
      mul_le_mul_of_nonneg_left hneither.2.le hb
    linarith
  have hm_comb :
      IsMeagre {x : I01 | (a • f + b • g) x ≤ a * meagreEssInfI01 f + b * meagreEssInfI01 g - ε} :=
    (hm_f.union hm_g).mono hsub
  have hle := le_csSup (meagreEssInfI01_set_nonempty_bddAbove hcomb_bdd).2 hm_comb
  rw [← meagreEssInfI01_def] at hle
  linarith

/-- `meagreEssInfI01` is positively homogeneous on bounded functions on `[0, 1]`. -/
theorem meagreEssInfI01_posHom {f : I01 → ℝ} (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    {c : ℝ} (hc : 0 ≤ c) :
    meagreEssInfI01 (c • f) = c * meagreEssInfI01 f := by
  obtain ⟨M, hM⟩ := hf_bdd
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul ℝ f, zero_mul]
    have h0_bdd : ∃ M₀ : ℝ, ∀ x : I01, |(0 : I01 → ℝ) x| ≤ M₀ := ⟨0, fun _ ↦ by simp⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hnot : ¬IsMeagre {x : I01 | (0 : I01 → ℝ) x ≤ ε} := by
        have huniv : {x : I01 | (0 : I01 → ℝ) x ≤ ε} = Set.univ := by ext; simp [hε.le]
        rw [huniv]
        exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
      by_contra hgt
      push Not at hgt
      exact hnot (isMeagre_sublevel_of_lt_meagreEssInfI01 h0_bdd (by linarith))
    · exact meagreEssInfI01_nonneg_of_nonneg h0_bdd fun _ ↦ le_rfl
  · have hcf_bdd : ∃ M' : ℝ, ∀ x, |(c • f) x| ≤ M' :=
      ⟨c * M, fun x ↦ by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hM x) hc⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hnot_f : ¬IsMeagre {x : I01 | f x ≤ meagreEssInfI01 f + ε / c} :=
        not_isMeagre_sublevel_of_meagreEssInfI01_lt ⟨M, hM⟩
          (lt_add_of_pos_right _ (div_pos hε hc_pos))
      have hset_eq : {x : I01 | (c • f) x ≤ c * meagreEssInfI01 f + ε} =
          {x : I01 | f x ≤ meagreEssInfI01 f + ε / c} := by
        ext x
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
        constructor
        · intro h
          have hdiv := (div_le_div_iff_of_pos_right hc_pos).mpr h
          rw [mul_div_cancel_left₀ _ hc_pos.ne', add_div, mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
          exact hdiv
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h hc
          rwa [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at hmul
      by_contra hgt
      push Not at hgt
      have hm_cf := isMeagre_sublevel_of_lt_meagreEssInfI01 hcf_bdd hgt
      rw [hset_eq] at hm_cf
      exact hnot_f hm_cf
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hm_f : IsMeagre {x : I01 | f x ≤ meagreEssInfI01 f - ε / c} :=
        isMeagre_sublevel_of_lt_meagreEssInfI01 ⟨M, hM⟩ (sub_lt_self _ (div_pos hε hc_pos))
      have hset_eq : {x : I01 | (c • f) x ≤ c * meagreEssInfI01 f - ε} =
          {x : I01 | f x ≤ meagreEssInfI01 f - ε / c} := by
        ext x
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
        constructor
        · intro h
          have hdiv := (div_le_div_iff_of_pos_right hc_pos).mpr h
          rw [mul_div_cancel_left₀ _ hc_pos.ne', sub_div, mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
          exact hdiv
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h hc
          rwa [mul_sub, mul_div_cancel₀ _ hc_pos.ne'] at hmul
      have hm_cf : IsMeagre {x : I01 | (c • f) x ≤ c * meagreEssInfI01 f - ε} := by
        rw [hset_eq]
        exact hm_f
      have hle := le_csSup (meagreEssInfI01_set_nonempty_bddAbove hcf_bdd).2 hm_cf
      rw [← meagreEssInfI01_def] at hle
      linarith

/-- `meagreEssInfI01` is cash-additive on bounded functions on `[0, 1]`. -/
theorem meagreEssInfI01_translate {f : I01 → ℝ} (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (a : ℝ) :
    meagreEssInfI01 (fun x ↦ f x + a) = meagreEssInfI01 f + a := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hfa_bdd : ∃ M' : ℝ, ∀ x, |f x + a| ≤ M' :=
    ⟨M + |a|, fun x ↦ by linarith [abs_add_le (f x) a, hM x]⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnot_f : ¬IsMeagre {x : I01 | f x ≤ meagreEssInfI01 f + ε} :=
      not_isMeagre_sublevel_of_meagreEssInfI01_lt ⟨M, hM⟩ (lt_add_of_pos_right _ hε)
    have hset_eq : {x : I01 | f x + a ≤ meagreEssInfI01 f + a + ε} =
        {x : I01 | f x ≤ meagreEssInfI01 f + ε} := by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    by_contra hgt
    push Not at hgt
    have hm := isMeagre_sublevel_of_lt_meagreEssInfI01 hfa_bdd hgt
    rw [hset_eq] at hm
    exact hnot_f hm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hm_f : IsMeagre {x : I01 | f x ≤ meagreEssInfI01 f - ε} :=
      isMeagre_sublevel_of_lt_meagreEssInfI01 ⟨M, hM⟩ (sub_lt_self _ hε)
    have hset_eq : {x : I01 | f x + a ≤ meagreEssInfI01 f + a - ε} =
        {x : I01 | f x ≤ meagreEssInfI01 f - ε} := by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    have hm : IsMeagre {x : I01 | f x + a ≤ meagreEssInfI01 f + a - ε} := by
      rw [hset_eq]
      exact hm_f
    have hle := le_csSup (meagreEssInfI01_set_nonempty_bddAbove hfa_bdd).2 hm
    rw [← meagreEssInfI01_def] at hle
    linarith

/-- `meagreEssInfI01` satisfies the Fatou property on uniformly bounded downward-converging
sequences on `[0, 1]`. -/
theorem meagreEssInfI01_fatou {f : ℕ → I01 → ℝ} {f₀ : I01 → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ n x, |f n x| ≤ M)
    (hant : Antitone f)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x))) :
    Filter.Tendsto (fun n ↦ meagreEssInfI01 (f n)) Filter.atTop (nhds (meagreEssInfI01 f₀)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf₀_bdd : ∃ M₀ : ℝ, ∀ x, |f₀ x| ≤ M₀ :=
    ⟨M, fun x ↦ le_of_tendsto' ((continuous_abs.tendsto (f₀ x)).comp (htend x)) fun n ↦ hM n x⟩
  have hf₀_le : ∀ n : ℕ, f₀ ≤ f n := fun n x ↦
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun _ hnm ↦ hant hnm x⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let a : ℝ := meagreEssInfI01 f₀ + ε / 3
  let b : ℝ := meagreEssInfI01 f₀ + 2 * ε / 3
  have ha_gt : meagreEssInfI01 f₀ < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_lt : b < meagreEssInfI01 f₀ + ε := by dsimp [b]; linarith
  have hnot_a : ¬IsMeagre {x : I01 | f₀ x ≤ a} :=
    not_isMeagre_sublevel_of_meagreEssInfI01_lt hf₀_bdd ha_gt
  have hcov : {x : I01 | f₀ x ≤ a} ⊆ ⋃ N : ℕ, ⋂ n ≥ N, {x : I01 | f n x ≤ b} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend x) (b - a) (sub_pos.mpr hab)
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, abs_lt] at hdist
    simp only [Set.mem_ofPred_eq]
    linarith [hdist.2]
  have hnot_union : ¬IsMeagre (⋃ N : ℕ, ⋂ n ≥ N, {x : I01 | f n x ≤ b}) :=
    fun hm ↦ hnot_a (hm.mono hcov)
  have hex_N : ∃ N : ℕ, ¬IsMeagre (⋂ n ≥ N, {x : I01 | f n x ≤ b}) := by
    by_contra! hall
    exact hnot_union (isMeagre_iUnion hall)
  obtain ⟨N, hN⟩ := hex_N
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : meagreEssInfI01 f₀ ≤ meagreEssInfI01 (f n) :=
    meagreEssInfI01_monotone hf₀_bdd ⟨M, hM n⟩ (hf₀_le n)
  have hnot_fn : ¬IsMeagre {x : I01 | f n x ≤ b} :=
    fun hm ↦ hN (hm.mono (Set.iInter₂_subset n hn))
  have hhigh_le : meagreEssInfI01 (f n) ≤ b := by
    by_contra hgt
    push Not at hgt
    exact hnot_fn (isMeagre_sublevel_of_lt_meagreEssInfI01 ⟨M, hM n⟩ hgt)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Restriction of `infUtilityI01` to bounded continuous functions `I01 →ᵇ ℝ`. -/
@[expose] def infUtilityBcfI01 (f : I01 →ᵇ ℝ) : ℝ :=
  infUtilityI01 f

/-- Unfolding lemma for `infUtilityBcfI01`. -/
theorem infUtilityBcfI01_def (f : I01 →ᵇ ℝ) :
    infUtilityBcfI01 f = infUtilityI01 f :=
  rfl

/-- Restriction of `meagreEssInfI01` to bounded continuous functions `I01 →ᵇ ℝ`. -/
@[expose] def meagreEssInfBcfI01 (f : I01 →ᵇ ℝ) : ℝ :=
  meagreEssInfI01 f

/-- Unfolding lemma for `meagreEssInfBcfI01`. -/
theorem meagreEssInfBcfI01_def (f : I01 →ᵇ ℝ) :
    meagreEssInfBcfI01 f = meagreEssInfI01 f :=
  rfl

private theorem bdd_of_bcf {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) :
    ∃ M : ℝ, ∀ x, |f x| ≤ M :=
  ⟨‖f‖, fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩

/-- `infUtilityBcfI01` is a coherent monetary utility function on `I01 →ᵇ ℝ`. -/
theorem isCoherentMonetaryUtility_infUtilityBcfI01 :
    IsCoherentMonetaryUtility infUtilityBcfI01 where
  concave := ⟨convex_univ, fun f _ g _ _ _ ha hb _ ↦
    infUtilityI01_concave (bddBelow_range_of_bdd (bdd_of_bcf f))
      (bddBelow_range_of_bdd (bdd_of_bcf g)) ha hb⟩
  nonneg_of_nonneg _ hf := infUtilityI01_nonneg_of_nonneg hf
  translate f a := infUtilityI01_translate (bddBelow_range_of_bdd (bdd_of_bcf f)) a
  posHom f _ hc := infUtilityI01_posHom (bddBelow_range_of_bdd (bdd_of_bcf f)) hc

/-- `infUtilityBcfI01` satisfies the Fatou property on `I01 →ᵇ ℝ`. -/
theorem hasFatouProperty_infUtilityBcfI01 :
    HasFatouProperty infUtilityBcfI01 := by
  intro f f₀ hant htend
  refine infUtilityI01_fatou ⟨max ‖f 0‖ ‖f₀‖, fun n x ↦ ?_⟩ hant htend
  have hfn_le : f n x ≤ f 0 x := hant (Nat.zero_le n) x
  have hf₀_le : f₀ x ≤ f n x :=
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun _ hnm ↦ hant hnm x⟩)
  have hlow0 : -‖f₀‖ ≤ f₀ x :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using f₀.norm_coe_le_norm x)).1
  have hhigh0 : f 0 x ≤ ‖f 0‖ :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using (f 0).norm_coe_le_norm x)).2
  rw [abs_le]
  exact ⟨by linarith [le_max_right ‖f 0‖ ‖f₀‖], by linarith [le_max_left ‖f 0‖ ‖f₀‖]⟩

/-- `meagreEssInfBcfI01` is a coherent monetary utility function on `I01 →ᵇ ℝ`. -/
theorem isCoherentMonetaryUtility_meagreEssInfBcfI01 :
    IsCoherentMonetaryUtility meagreEssInfBcfI01 where
  concave := ⟨convex_univ, fun f _ g _ _ _ ha hb _ ↦
    meagreEssInfI01_concave (bdd_of_bcf f) (bdd_of_bcf g) ha hb⟩
  nonneg_of_nonneg _ hf := meagreEssInfI01_nonneg_of_nonneg (bdd_of_bcf _) hf
  translate f a := meagreEssInfI01_translate (bdd_of_bcf f) a
  posHom f _ hc := meagreEssInfI01_posHom (bdd_of_bcf f) hc

/-- `meagreEssInfBcfI01` satisfies the Fatou property on `I01 →ᵇ ℝ`. -/
theorem hasFatouProperty_meagreEssInfBcfI01 :
    HasFatouProperty meagreEssInfBcfI01 := by
  intro f f₀ hant htend
  refine meagreEssInfI01_fatou ⟨max ‖f 0‖ ‖f₀‖, fun n x ↦ ?_⟩ hant htend
  have hfn_le : f n x ≤ f 0 x := hant (Nat.zero_le n) x
  have hf₀_le : f₀ x ≤ f n x :=
    le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨n, fun _ hnm ↦ hant hnm x⟩)
  have hlow0 : -‖f₀‖ ≤ f₀ x :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using f₀.norm_coe_le_norm x)).1
  have hhigh0 : f 0 x ≤ ‖f 0‖ :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using (f 0).norm_coe_le_norm x)).2
  rw [abs_le]
  exact ⟨by linarith [le_max_right ‖f 0‖ ‖f₀‖], by linarith [le_max_left ‖f 0‖ ‖f₀‖]⟩

/-- On every continuous function `f : C(I01, ℝ)`, `infUtilityI01 f = meagreEssInfI01 f`. -/
theorem infUtilityI01_eq_meagreEssInfI01_of_continuous (f : C(I01, ℝ)) :
    infUtilityI01 f = meagreEssInfI01 f := by
  have hf_bdd_below : BddBelow (Set.range f) := (isCompact_range f.continuous).bddBelow
  have hf_bdd_above : BddAbove (Set.range f) := (isCompact_range f.continuous).bddAbove
  have hf_bdd : ∃ M : ℝ, ∀ x : I01, |f x| ≤ M := by
    obtain ⟨m, hm⟩ := hf_bdd_below
    obtain ⟨M, hM⟩ := hf_bdd_above
    refine ⟨max |m| |M|, fun x ↦ ?_⟩
    have h1 : m ≤ f x := hm ⟨x, rfl⟩
    have h2 : f x ≤ M := hM ⟨x, rfl⟩
    have h3 : -|m| ≤ m := neg_abs_le m
    have h4 : M ≤ |M| := le_abs_self M
    rw [abs_le]
    exact ⟨by linarith [le_max_left |m| |M|], by linarith [le_max_right |m| |M|]⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hemp : {x : I01 | f x ≤ infUtilityI01 f - ε} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [infUtilityI01_le hf_bdd_below x]
    have hm : IsMeagre {x : I01 | f x ≤ infUtilityI01 f - ε} := by
      rw [hemp]
      exact IsMeagre.empty
    have hle := le_csSup (meagreEssInfI01_set_nonempty_bddAbove hf_bdd).2 hm
    rw [← meagreEssInfI01_def] at hle
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ :=
      (csInf_lt_iff hf_bdd_below (Set.range_nonempty f)).mp (lt_add_of_pos_right _ hε)
    have hopen : IsOpen {x : I01 | f x < infUtilityI01 f + ε} :=
      isOpen_Iio.preimage f.continuous
    have hnot_meagre_open : ¬IsMeagre {x : I01 | f x < infUtilityI01 f + ε} :=
      not_isMeagre_of_isOpen hopen ⟨x₀, hx₀⟩
    have hnot_meagre : ¬IsMeagre {x : I01 | f x ≤ infUtilityI01 f + ε} :=
      fun hm ↦ hnot_meagre_open (hm.mono fun _ (hx : f _ < infUtilityI01 f + ε) ↦ hx.le)
    by_contra hgt
    push Not at hgt
    exact hnot_meagre (isMeagre_sublevel_of_lt_meagreEssInfI01 hf_bdd hgt)

/-- On every bounded continuous function `f : I01 →ᵇ ℝ`, `infUtilityI01 f = meagreEssInfI01 f`. -/
theorem infUtilityI01_eq_meagreEssInfI01_of_bcf (f : I01 →ᵇ ℝ) :
    infUtilityI01 f = meagreEssInfI01 f :=
  infUtilityI01_eq_meagreEssInfI01_of_continuous f.toContinuousMap

/-- The indicator function on `I01 = [0, 1]` of the irrational numbers in `[0, 1]`. -/
def irrationalIndicatorI01 : I01 → ℝ :=
  (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ))ᶜ.indicator (fun _ ↦ (1 : ℝ))

/-- Unfolding lemma for `irrationalIndicatorI01`. -/
theorem irrationalIndicatorI01_def :
    irrationalIndicatorI01 =
      (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ))ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
  ext x
  rfl

private theorem countable_rat_I01 :
    (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) : Set I01).Countable :=
  (Set.countable_range _).preimage Subtype.val_injective

private theorem isMeagre_singleton_I01 (x : I01) :
    IsMeagre ({x} : Set I01) := by
  refine IsNowhereDense.isMeagre ?_
  rw [isClosed_singleton.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨r, hr_pos, hball⟩ := hy
  have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset (mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, hball⟩)))
  subst hyx
  let δ : ℝ := min (r / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  by_cases hx_half : (y : ℝ) ≤ 1 / 2
  · let z : I01 := ⟨(y : ℝ) + δ,
      ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
    have hz_ball : z ∈ Metric.ball y r := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : |(z : ℝ) - (y : ℝ)| = δ := by
        simp [z, abs_of_pos hδ_pos]
      linarith
    have hz_eq : z = y := Set.mem_singleton_iff.mp (hball hz_ball)
    have : (z : ℝ) = (y : ℝ) := congrArg Subtype.val hz_eq
    dsimp [z] at this
    linarith
  · push Not at hx_half
    let z : I01 := ⟨(y : ℝ) - δ,
      ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
    have hz_ball : z ∈ Metric.ball y r := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : |(z : ℝ) - (y : ℝ)| = δ := by
        have hsub : (z : ℝ) - (y : ℝ) = -δ := by simp [z]
        rw [hsub, abs_neg, abs_of_pos hδ_pos]
      linarith
    have hz_eq : z = y := Set.mem_singleton_iff.mp (hball hz_ball)
    have : (z : ℝ) = (y : ℝ) := congrArg Subtype.val hz_eq
    dsimp [z] at this
    linarith

/-- `irrationalIndicatorI01` is Borel measurable on `[0, 1]`. -/
theorem measurable_irrationalIndicatorI01 :
    Measurable irrationalIndicatorI01 :=
  measurable_const.indicator countable_rat_I01.measurableSet.compl

/-- `irrationalIndicatorI01` is bounded by `1` on `[0, 1]`. -/
theorem bdd_irrationalIndicatorI01 :
    ∀ x : I01, |irrationalIndicatorI01 x| ≤ 1 := by
  intro x
  by_cases hx : x ∈ (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ))ᶜ
  · simp [irrationalIndicatorI01, hx]
  · simp [irrationalIndicatorI01, hx]

/-- `infUtilityI01 irrationalIndicatorI01 = 0`. -/
theorem infUtilityI01_irrationalIndicatorI01 :
    infUtilityI01 irrationalIndicatorI01 = 0 := by
  refine le_antisymm ?_ (infUtilityI01_nonneg_of_nonneg fun x ↦ ?_)
  · let x₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have hx₀ : irrationalIndicatorI01 x₀ = 0 := by
      have hmem : x₀ ∈ Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := ⟨0, by simp [x₀]⟩
      simp [irrationalIndicatorI01, hmem]
    calc
      infUtilityI01 irrationalIndicatorI01 ≤ irrationalIndicatorI01 x₀ :=
        infUtilityI01_le (bddBelow_range_of_bdd ⟨1, bdd_irrationalIndicatorI01⟩) x₀
      _ = 0 := hx₀
  · by_cases hx : x ∈ (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ))ᶜ
    · simp [irrationalIndicatorI01, hx]
    · simp [irrationalIndicatorI01, hx]

/-- `meagreEssInfI01 irrationalIndicatorI01 = 1`. -/
theorem meagreEssInfI01_irrationalIndicatorI01 :
    meagreEssInfI01 irrationalIndicatorI01 = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnot : ¬IsMeagre {x : I01 | irrationalIndicatorI01 x ≤ 1 + ε} := by
      have huniv : {x : I01 | irrationalIndicatorI01 x ≤ 1 + ε} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        linarith [(abs_le.mp (bdd_irrationalIndicatorI01 x)).2]
      rw [huniv]
      exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
    by_contra hgt
    push Not at hgt
    exact hnot (isMeagre_sublevel_of_lt_meagreEssInfI01 ⟨1, bdd_irrationalIndicatorI01⟩ hgt)
  · have hQ_meagre : IsMeagre (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) : Set I01) := by
      rw [← Set.biUnion_of_singleton (Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) : Set I01)]
      exact isMeagre_biUnion countable_rat_I01 fun x _ ↦ isMeagre_singleton_I01 x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub : {x : I01 | irrationalIndicatorI01 x ≤ 1 - ε} ⊆
        Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      by_contra hnotQ
      have h1 : irrationalIndicatorI01 x = 1 := by
        simp [irrationalIndicatorI01, hnotQ]
      linarith
    have hm : IsMeagre {x : I01 | irrationalIndicatorI01 x ≤ 1 - ε} :=
      hQ_meagre.mono hsub
    have hle := le_csSup
      (meagreEssInfI01_set_nonempty_bddAbove ⟨1, bdd_irrationalIndicatorI01⟩).2 hm
    rw [← meagreEssInfI01_def] at hle
    linarith

/-- Non-uniqueness of the Fatou extension on `[0, 1]`: `infUtilityI01` and `meagreEssInfI01`
agree on all continuous functions on `[0, 1]`, yet take distinct values on the bounded Borel
indicator function `irrationalIndicatorI01`. -/
theorem infUtilityI01_irrationalIndicatorI01_ne_meagreEssInfI01 :
    infUtilityI01 irrationalIndicatorI01 ≠ meagreEssInfI01 irrationalIndicatorI01 := by
  rw [infUtilityI01_irrationalIndicatorI01, meagreEssInfI01_irrationalIndicatorI01]
  norm_num

end NonUniquenessCounterexample

end Papers.arxiv_2209_08137
