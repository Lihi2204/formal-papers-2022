module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.FormulationsAndExistence
public import Papers.arxiv_2212_09178.Quadrangles

import PaperLib.Data.EReal.Lattice
import Papers.arxiv_2212_09178.Equivalence
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The `ε`-SVR and `ν`-SVR Error-Shaping Decompositions

Formalizes Section 4.2 of Anton Malandii and Stan Uryasev, *Support Vector Regression: Risk
Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean axioms: Problem 4.2
(`\label{Generalized Regression Problem}`, Eq. `(4.3)`), error-shaping and linear regression
decompositions (Theorem 4.3 `\label{error shaping th}` Eq. `(4.4)`, Corollary 4.4 Eq. `(4.5)`),
choice-of-`ε` degeneracy and strict-positivity results (Remark 5, Eqs. `(4.6)–(4.7)`),
`ν`-SVR and `ε`-SVR decompositions (Corollary 4.5 `\label{error shap coroll}`, Eqs. `(4.8)–(4.9)`,
using `vapnikDeviation`/`vapnikStatistic` directly since `vapnikError` fails `(E4)` for `ε > 0`),
and a non-trivial `Fin 3` witness (`w* ≠ 0`).

## Main declarations

* `Papers.arxiv_2212_09178.memLp_linearSlopeResidual`,
  `Papers.arxiv_2212_09178.memLp_linearResidual`,
  `Papers.arxiv_2212_09178.error_shaping_decomposition_regression`,
  `Papers.arxiv_2212_09178.affine_error_shaping_decomposition`,
  `Papers.arxiv_2212_09178.linear_regression_decomposition`,
  `Papers.arxiv_2212_09178.linear_regression_regular_of_memLp`: error-shaping and linear
  regression decompositions (Theorem 4.3 and Corollary 4.4).
* `Papers.arxiv_2212_09178.epsSVR_degenerate_of_ae_abs_sub_le`,
  `Papers.arxiv_2212_09178.epsSVR_degenerate_of_essSup_sub_essInf_le`,
  `Papers.arxiv_2212_09178.epsSVR_zero_optimal_of_essSup_abs_le`,
  `Papers.arxiv_2212_09178.ae_abs_sub_le_of_stochEpsSVRObj_eq_zero`,
  `Papers.arxiv_2212_09178.pos_stochEpsSVRObj_zero_slope_of_lt_essSup_sub_essInf`,
  `Papers.arxiv_2212_09178.epsSVR_eq_zero_iff_essSup_sub_essInf_le`: choice-of-`ε`
  degeneracy and strict-positivity characterizations (Remark 5, Eqs. `(4.6)–(4.7)`).
* `Papers.arxiv_2212_09178.nuSVR_decomposition`,
  `Papers.arxiv_2212_09178.epsSVR_decomposition`,
  `Papers.arxiv_2212_09178.epsSVR_decomposition_of_mem_alphaSet`,
  `Papers.arxiv_2212_09178.epsSVR_decomposition_of_lt_essSup_sub_essInf`,
  `Papers.arxiv_2212_09178.exists_nontrivial_svr_decomposition_witness`: `ν`-SVR and `ε`-SVR
  decompositions (Corollary 4.5, Eqs. `(4.8)–(4.9)`) and non-trivial `Fin 3` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 4.2 (Problem 4.2 `\label{Generalized Regression Problem}` Eq. `(4.3)`, Theorem 4.3
  `\label{error shaping th}` Eq. `(4.4)`, Corollary 4.4 Eq. `(4.5)`, Remark 5
  `\label{selection of eps}`–`\label{selection of eps fin}` Eqs. `(4.6)–(4.7)`, Corollary 4.5
  `\label{error shap coroll}` Eqs. `(4.8)–(4.9)`).

## Formalization notes

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) for the Quantile Symmetric
Average Quadrangle statistic `vapnikShiftedQuantileStatistic` in
`epsSVR_decomposition_of_mem_alphaSet` and `epsSVR_decomposition_of_lt_essSup_sub_essInf`.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

section InternalHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private lemma memLp_inner {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) (w : EuclideanSpace ℝ (Fin n)) : MemLp (fun ω ↦ ⟪w, X ω⟫) 2 P :=
  (hX.norm.const_mul ‖w‖).mono'
    ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm w (X ω))

/-- `L²(P)` membership of the slope-only linear regression residual `Y - ⟪w, X⟫`. -/
theorem memLp_linearSlopeResidual {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (w : EuclideanSpace ℝ (Fin n)) :
    MemLp (linearSlopeResidual X Y w) 2 P := by
  rw [linearSlopeResidual_def]; exact hY.sub (memLp_inner hX w)

/-- `L²(P)` membership of the full affine linear regression residual `Y - (⟪w, X⟫ + b)`. -/
theorem memLp_linearResidual {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    MemLp (linearResidual X Y w b) 2 P := by
  rw [linearResidual_def]; exact hY.sub ((memLp_inner hX w).add (memLp_const b))

omit [MeasurableSpace Ω] in
private lemma linearResidual_eq_slope_sub (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    linearResidual X Y w b = fun ω ↦ linearSlopeResidual X Y w ω - b := by
  ext ω; rw [linearResidual_apply, linearSlopeResidual_apply]; ring

private lemma regressionResidualLp_linearSlope_ae {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (w : EuclideanSpace ℝ (Fin n)) :
    (regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫) : Ω → ℝ) =ᵐ[P]
      linearSlopeResidual X Y w := by
  have hi := memLp_inner hX w; rw [regressionResidualLp_of_memLp hi]
  filter_upwards [Lp.coeFn_sub (hY.toLp Y) (hi.toLp _), hY.coeFn_toLp, hi.coeFn_toLp]
    with ω hs hYω hiω; rw [hs, Pi.sub_apply, hYω, hiω, linearSlopeResidual_apply]

private lemma regressionResidualLp_linear_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫ + b) : Ω → ℝ) =ᵐ[P]
      linearResidual X Y w b := by
  rw [regressionResidualLp_add_const (memLp_inner hX w) b, linearResidual_eq_slope_sub]
  filter_upwards [Lp.coeFn_sub (regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫))
      (Lp.const 2 P b), regressionResidualLp_linearSlope_ae hX hY w, Lp.coeFn_const 2 P b]
    with ω hs hZ hc; rw [hs, Pi.sub_apply, hZ, hc, Function.const_apply]

private lemma essSup_le_coe_iff_local {P : Measure Ω} {X : Ω → ℝ} {z : ℝ} :
    essSup (fun ω ↦ (X ω : EReal)) P ≤ (z : EReal) ↔ ∀ᵐ ω ∂P, X ω ≤ z :=
  ⟨fun hz ↦ (ae_le_essSup (f := fun ω ↦ (X ω : EReal)) (μ := P)).mono fun _ hω ↦
      EReal.coe_le_coe_iff.mp (hω.trans hz),
   fun hz ↦ by rw [essSup_eq_sInf]; exact sInf_le (measure_mono_null
     (fun _ (h : (z : EReal) < _) ↦ (EReal.coe_lt_coe_iff.mp h).not_ge) (ae_iff.mp hz))⟩

private lemma ae_abs_sub_midpoint_le_of_essSup_sub_essInf_le {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {ε : ℝ}
    (hspan : essSup (fun ω ↦ (Z ω : EReal)) P - essInf (fun ω ↦ (Z ω : EReal)) P ≤
      ((2 * ε : ℝ) : EReal)) :
    ∀ᵐ ω ∂P, |Z ω - ((essInf (fun ω ↦ (Z ω : EReal)) P).toReal +
      (essSup (fun ω ↦ (Z ω : EReal)) P).toReal) / 2| ≤ ε := by
  have hi_top : essInf (fun ω ↦ (Z ω : EReal)) P ≠ ⊤ := fun h ↦
    let ⟨ω, hω⟩ := ((ae_essInf_le (f := fun ω ↦ (Z ω : EReal)) (μ := P)).mono fun _ h0 ↦
      top_le_iff.mp (h ▸ h0)).exists; EReal.coe_ne_top (Z ω) hω
  have hs_bot : essSup (fun ω ↦ (Z ω : EReal)) P ≠ ⊥ := fun h ↦
    let ⟨ω, hω⟩ := ((ae_le_essSup (f := fun ω ↦ (Z ω : EReal)) (μ := P)).mono fun _ h0 ↦
      le_bot_iff.mp (h ▸ h0)).exists; EReal.coe_ne_bot (Z ω) hω
  have hm : ((essInf (fun ω ↦ (Z ω : EReal)) P).toReal : EReal) =
      essInf (fun ω ↦ (Z ω : EReal)) P := EReal.coe_toReal hi_top fun h ↦
    (EReal.coe_lt_top (2 * ε)).not_ge (by rwa [h, EReal.sub_bot hs_bot] at hspan)
  have hM : ((essSup (fun ω ↦ (Z ω : EReal)) P).toReal : EReal) =
      essSup (fun ω ↦ (Z ω : EReal)) P := EReal.coe_toReal (fun h ↦
    (EReal.coe_lt_top (2 * ε)).not_ge (by rwa [h, EReal.top_sub hi_top] at hspan)) hs_bot
  have hMm : (essSup (fun ω ↦ (Z ω : EReal)) P).toReal -
      (essInf (fun ω ↦ (Z ω : EReal)) P).toReal ≤ 2 * ε := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_sub, hm, hM]
  filter_upwards [ae_essInf_le (f := fun ω ↦ (Z ω : EReal)) (μ := P),
    ae_le_essSup (f := fun ω ↦ (Z ω : EReal)) (μ := P)] with ω h1 h2
  rw [← hm, EReal.coe_le_coe_iff] at h1; rw [← hM, EReal.coe_le_coe_iff] at h2
  rw [abs_le]; constructor <;> linarith

private lemma essSup_sub_essInf_le_of_ae_abs_sub_le {P : Measure Ω} {Z : Ω → ℝ} {c ε : ℝ}
    (hZ : ∀ᵐ ω ∂P, |Z ω - c| ≤ ε) : essSup (fun ω ↦ (Z ω : EReal)) P -
      essInf (fun ω ↦ (Z ω : EReal)) P ≤ ((2 * ε : ℝ) : EReal) := by
  have hsup : essSup (fun ω ↦ (Z ω : EReal)) P ≤ ((c + ε : ℝ) : EReal) :=
    essSup_le_coe_iff_local.mpr (hZ.mono fun _ hω ↦ by linarith [(abs_le.mp hω).2])
  have hinf : ((c - ε : ℝ) : EReal) ≤ essInf (fun ω ↦ (Z ω : EReal)) P := by
    rw [essInf_eq_sSup]; exact le_sSup (measure_mono_null (fun _ (h : (Z _ : EReal) < _) ↦
      (EReal.coe_lt_coe_iff.mp h).not_ge) (ae_iff.mp (hZ.mono fun _ hω ↦ by
        linarith [(abs_le.mp hω).1])))
  exact (EReal.sub_le_sub hsup hinf).trans_eq (by rw [← EReal.coe_sub]; congr 1; ring)

private lemma ae_abs_le_of_vapnikErrorReal_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ε : ℝ} {Z : Ω → ℝ} (hZ : Integrable Z P) (h0 : vapnikErrorReal P ε Z = 0) :
    ∀ᵐ ω ∂P, |Z ω| ≤ ε := by
  have hint : Integrable (fun ω ↦ vapnikLoss ε (Z ω)) P :=
    ((hZ.abs.sub (integrable_const ε)).sup (integrable_const 0)).congr
      (Eventually.of_forall fun ω ↦ by simp [vapnikLoss_apply])
  refine ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ by
    rw [vapnikLoss_apply]; exact le_max_right _ _) hint).mp
      (by simpa [vapnikErrorReal_apply] using h0)).mono fun ω hω ↦ ?_
  dsimp only at hω; rw [vapnikLoss_apply, Pi.zero_apply] at hω; linarith [le_max_left (|Z ω| - ε) 0]

private lemma cvarNorm_nonneg_local {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) : 0 ≤ cvarNorm P α Z := by
  have _ := (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr ‹_›
  have hint : 0 ≤ ∫ x : ℝ, x ∂(P.map (fun ω ↦ |Z ω|)) := by
    rw [integral_map (f := fun x : ℝ ↦ x) hZ.abs.aemeasurable aestronglyMeasurable_id]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  rw [cvarNorm_apply, rvExpectedShortfall_apply]
  exact mul_nonneg (sub_nonneg.mpr hα.2.le)
    (hint.trans (integral_le_expectedShortfall (integrable_id_map_abs hZ) hα))

private lemma vapnikErrorReal_congr_ae_local {P : Measure Ω} (ε : ℝ) {Z₁ Z₂ : Ω → ℝ}
    (hZ : Z₁ =ᵐ[P] Z₂) : vapnikErrorReal P ε Z₁ = vapnikErrorReal P ε Z₂ := by
  rw [vapnikErrorReal_apply, vapnikErrorReal_apply]
  exact integral_congr_ae (hZ.mono fun _ hω ↦ by dsimp only; rw [hω])

private lemma cvarNormDeviationReal_congr_ae_local {P : Measure Ω} (α : ℝ) {Z₁ Z₂ : Ω → ℝ}
    (hZ : Z₁ =ᵐ[P] Z₂) : cvarNormDeviationReal P α Z₁ = cvarNormDeviationReal P α Z₂ := by
  have hs : (fun ω ↦ Z₁ ω - ∫ ω', Z₁ ω' ∂P) =ᵐ[P] fun ω ↦ Z₂ ω - ∫ ω', Z₂ ω' ∂P :=
    hZ.mono fun _ hω ↦ by dsimp only; rw [hω, integral_congr_ae hZ]
  rw [cvarNormDeviationReal_apply, cvarNormDeviationReal_apply, cvarNormRiskReal_apply,
    cvarNormRiskReal_apply, rvExpectedShortfall_congr_ae hs, rvExpectedShortfall_congr_ae hs]

private lemma vapnikAlphaSet_congr_ae_local {P : Measure Ω} (ε : ℝ) {Z₁ Z₂ : Ω → ℝ}
    (hZ : Z₁ =ᵐ[P] Z₂) : vapnikAlphaSet P ε Z₁ = vapnikAlphaSet P ε Z₂ := by
  ext α; simp only [mem_vapnikAlphaSet_iff, rvQuantileInterval_def, Measure.map_congr hZ]

private lemma vapnikShiftedQuantileStatistic_congr_ae_local {P : Measure Ω} (ε α : ℝ)
    {Z₁ Z₂ : Ω → ℝ} (hZ : Z₁ =ᵐ[P] Z₂) :
    vapnikShiftedQuantileStatistic P ε α Z₁ = vapnikShiftedQuantileStatistic P ε α Z₂ := by
  ext c; simp only [mem_vapnikShiftedQuantileStatistic_iff, rvQuantileInterval_def,
    Measure.map_congr hZ]

omit [MeasurableSpace Ω] in
private lemma iInf_prod_eq_of_section_min {α β : Type*} [Nonempty α] [Nonempty β]
    (f : α → β → ℝ) (g : α → ℝ) (hg_nn : ∀ a, 0 ≤ g a) (hle : ∀ a b, g a ≤ f a b)
    (heq : ∀ a, ∃ b, f a b = g a) : (⨅ p : α × β, f p.1 p.2) = ⨅ a : α, g a :=
  le_antisymm
    (le_ciInf fun a ↦ let ⟨b, hb⟩ := heq a
      (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact (hg_nn p.1).trans (hle p.1 p.2)⟩ (a, b)).trans_eq
        hb)
    (le_ciInf fun p ↦ (ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact hg_nn a⟩ p.1).trans (hle p.1 p.2))

end InternalHelpers

section ErrorShapingAndLinearRegression
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- **Theorem 4.3 (`\label{error shaping th}`, Eq. `(4.4)` — Error Shaping Decomposition of
Problem 4.2, Eq. `(4.3)`)**: for regular `E` and
shift-invariant `L²`-measurable `F` with a finite-error member, gives optimal values
(`F₀ = {f ∈ F | 0 ∈ S(Y - f(X))}`) and unshifted/shifted `(f*, c*)` argmin equivalences. -/
theorem error_shaping_decomposition_regression {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Lp ℝ 2 P → EReal} (hE : IsRegularErrorMeasure P E)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Lp ℝ 2 P}
    {F : Set (EuclideanSpace ℝ (Fin n) → ℝ)} (hF_lp : ∀ f ∈ F, MemLp (fun ω ↦ f (X ω)) 2 P)
    (hF_shift : ∀ f ∈ F, ∀ c : ℝ, (fun x ↦ f x + c) ∈ F)
    (hfin : ∃ f₀ ∈ F, E (regressionResidualLp P X Y f₀) < ⊤) :
    let Z := regressionResidualLp P X Y
    let F₀ := {f ∈ F | 0 ∈ quadrangleStatistic P E (Z f)}
    ((⨅ f ∈ F, E (Z f)) = ⨅ f ∈ F₀, quadrangleDeviationOfError P E (Z f)) ∧
    ((⨅ f ∈ F, E (Z f)) = ⨅ f ∈ F, quadrangleDeviationOfError P E (Z f)) ∧
    (∀ fStar ∈ F,
      (IsMinOn (fun f ↦ E (Z f)) F fStar ↔ 0 ∈ quadrangleStatistic P E (Z fStar) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F₀ fStar) ∧
      (IsMinOn (fun f ↦ E (Z f)) F fStar ↔ 0 ∈ quadrangleStatistic P E (Z fStar) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F fStar)) ∧
    (∀ fStar ∈ F, ∀ cStar : ℝ,
      IsMinOn (fun f ↦ E (Z f)) F (fun x ↦ fStar x + cStar) ↔
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F fStar ∧
          cStar ∈ quadrangleStatistic P E (Z fStar)) := by
  intro Z F₀
  have hD_le (f) : quadrangleDeviationOfError P E (Z f) ≤ E (Z f) := by
    rw [quadrangleDeviationOfError_apply]; exact (iInf_le (fun c : ℝ ↦ E (Z f - Lp.const 2 P c))
      0).trans_eq (by simp)
  have h0_iff (f) : 0 ∈ quadrangleStatistic P E (Z f) ↔
      E (Z f) = quadrangleDeviationOfError P E (Z f) := by rw [mem_quadrangleStatistic_iff]; simp
  have hD_shift {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ F) (c : ℝ) :
      Z (fun x ↦ f x + c) = Z f - Lp.const 2 P c ∧
        quadrangleDeviationOfError P E (Z (fun x ↦ f x + c)) =
          quadrangleDeviationOfError P E (Z f) := by
    have hZ := regressionResidualLp_add_const (Y := Y) (hF_lp f hf) c
    refine ⟨hZ, ?_⟩; dsimp only [Z]
    rw [hZ, sub_eq_add_neg, ← (Lp.const 2 P).map_neg, quadrangleDeviationOfError_add_const]
  have hval_D : (⨅ f ∈ F₀, quadrangleDeviationOfError P E (Z f)) =
      ⨅ f ∈ F, quadrangleDeviationOfError P E (Z f) := by
    refine le_antisymm (le_iInf₂ fun f hf ↦ ?_) (le_iInf₂ fun f hf ↦ iInf₂_le f hf.1)
    by_cases htop : quadrangleDeviationOfError P E (Z f) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨c, hc⟩ := hE.quadrangleStatistic_nonempty (lt_top_iff_ne_top.mpr htop)
      obtain ⟨hZg, hDg⟩ := hD_shift hf c; rw [mem_quadrangleStatistic_iff] at hc
      exact (iInf₂_le (fun x ↦ f x + c)
        ⟨hF_shift f hf c, by rw [h0_iff, hDg, hZg, hc]⟩).trans_eq hDg
  have hval_ED : (⨅ f ∈ F, E (Z f)) = ⨅ f ∈ F₀, quadrangleDeviationOfError P E (Z f) :=
    le_antisymm (le_iInf₂ fun f hf ↦ by rw [← (h0_iff f).mp hf.2]; exact iInf₂_le f hf.1)
      (le_iInf₂ fun f hf ↦ (hval_D ▸ iInf₂_le f hf).trans (hD_le f))
  have hmin (fStar) (hfStar : fStar ∈ F) :=
    let heq := error_shaping_decomposition hE hF_lp hF_shift hfin hfStar
    have hlt : IsMinOn (fun f ↦ E (Z f)) F fStar ↔
        IsMinOn (fun f ↦ E (Z f)) F fStar ∧ E (Z fStar) < ⊤ :=
      ⟨fun h ↦ let ⟨f₀, hf₀, hf₀_lt⟩ := hfin; ⟨h, (h hf₀).trans_lt hf₀_lt⟩, And.left⟩
    And.intro (hlt.trans heq.1) (hlt.trans heq.2)
  refine ⟨hval_ED, hval_ED.trans hval_D, hmin, fun fStar hfStar cStar ↦ ?_⟩
  obtain ⟨hZg, hDg⟩ := hD_shift hfStar cStar
  have hstat : 0 ∈ quadrangleStatistic P E (Z (fun x ↦ fStar x + cStar)) ↔
      cStar ∈ quadrangleStatistic P E (Z fStar) := by
    rw [mem_quadrangleStatistic_iff, mem_quadrangleStatistic_iff, hDg, hZg]; simp
  have hD_min : IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F
      (fun x ↦ fStar x + cStar) ↔ IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F fStar :=
    by simp only [isMinOn_iff, hDg]
  exact (hmin _ (hF_shift fStar hfStar cStar)).2.trans (by rw [hstat, hD_min, and_comm])

/-- General regularized affine error-shaping decomposition on `Lp ℝ 2 P` for any `E` and `R`
(supporting Corollary 4.4 Eq. `(4.5)` and Corollary 4.5 Eqs. `(4.8)–(4.9)`). -/
theorem affine_error_shaping_decomposition {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Lp ℝ 2 P → EReal) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (Y : Lp ℝ 2 P) :
    let Zaff := fun w b ↦ regressionResidualLp P X Y (fun x ↦ ⟪w, x⟫ + b)
    let Zlin := fun w ↦ regressionResidualLp P X Y (fun x ↦ ⟪w, x⟫)
    ((⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, E (Zaff p.1 p.2) + (R p.1 : EReal)) =
      ⨅ w : EuclideanSpace ℝ (Fin n), quadrangleDeviationOfError P E (Zlin w) + (R w : EReal)) ∧
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ E (Zaff p.1 p.2) + (R p.1 : EReal))
          univ (wStar, bStar) ↔
        IsMinOn (fun w ↦ quadrangleDeviationOfError P E (Zlin w) + (R w : EReal)) univ wStar ∧
          bStar ∈ quadrangleStatistic P E (Zlin wStar)) := by
  intro Zaff Zlin
  have hres (w b) : Zaff w b = Zlin w - Lp.const 2 P b :=
    regressionResidualLp_add_const (memLp_inner hX w) b
  refine ⟨iInf_prod.trans (iInf_congr fun w ↦ by
      simp_rw [hres w, quadrangleDeviationOfError_apply, EReal.iInf_add_coe]), fun wStar bStar ↦ ?_⟩
  simp only [isMinOn_univ_iff, mem_quadrangleStatistic_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hmin_w, hbStar⟩ ⟨w, b⟩ ↦ ?_⟩
  · have hb : E (Zlin wStar - Lp.const 2 P bStar) =
        quadrangleDeviationOfError P E (Zlin wStar) := by
      rw [quadrangleDeviationOfError_apply]
      exact le_antisymm (le_iInf fun b ↦ (EReal.add_le_add_iff_coe_right (R wStar)).mp
        (by simpa only [hres] using hmin (wStar, b))) (iInf_le _ bStar)
    refine ⟨fun w ↦ ?_, hb⟩
    rw [← hb, ← hres wStar bStar, quadrangleDeviationOfError_apply, EReal.iInf_add_coe]
    exact le_iInf fun b ↦ (by simpa only [hres] using hmin (w, b))
  · calc E (Zaff wStar bStar) + (R wStar : EReal)
        = quadrangleDeviationOfError P E (Zlin wStar) + (R wStar : EReal) := by rw [hres, hbStar]
      _ ≤ quadrangleDeviationOfError P E (Zlin w) + (R w : EReal) := hmin_w w
      _ ≤ E (Zaff w b) + (R w : EReal) := by
          rw [hres, quadrangleDeviationOfError_apply]; dsimp only [Zlin]
          exact add_le_add (iInf_le (fun c : ℝ ↦ E (Zlin w - Lp.const 2 P c)) b) le_rfl

/-- **Corollary 4.4 (`Linear Regression`, Eq. `(4.5)`)**: affine specialization of Problem 4.2
(Eq. `(4.3)`) and Theorem 4.3 on `Lp ℝ 2 P` (`Y`); see also `linear_regression_regular_of_memLp`
for `Y : Ω → ℝ` in `L²(P)`. -/
theorem linear_regression_decomposition {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Lp ℝ 2 P → EReal) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (Y : Lp ℝ 2 P) :
    let Zaff := fun w b ↦ regressionResidualLp P X Y (fun x ↦ ⟪w, x⟫ + b)
    let Zlin := fun w ↦ regressionResidualLp P X Y (fun x ↦ ⟪w, x⟫)
    ((⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, E (Zaff p.1 p.2)) =
      ⨅ w : EuclideanSpace ℝ (Fin n), quadrangleDeviationOfError P E (Zlin w)) ∧
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ E (Zaff p.1 p.2)) univ (wStar, bStar) ↔
        IsMinOn (fun w ↦ quadrangleDeviationOfError P E (Zlin w)) univ wStar ∧
          bStar ∈ quadrangleStatistic P E (Zlin wStar)) := by
  simpa only [EReal.coe_zero, add_zero] using affine_error_shaping_decomposition E (fun _ ↦ 0) hX Y

/-- **Corollary 4.4 (`Linear Regression`, Eq. `(4.5)`) for `Y : Ω → ℝ` in `L²(P)`**: under
regular `E` with a finite-error residual, adds nonemptiness of `quadrangleStatistic` and
finiteness at minimizers. -/
theorem linear_regression_regular_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Lp ℝ 2 P → EReal} (hE : IsRegularErrorMeasure P E)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hfin : ∃ p₀ : EuclideanSpace ℝ (Fin n) × ℝ,
      E ((memLp_linearResidual hX hY p₀.1 p₀.2).toLp (linearResidual X Y p₀.1 p₀.2)) < ⊤) :
    let ZbarLp := fun w ↦ (memLp_linearSlopeResidual hX hY w).toLp (linearSlopeResidual X Y w)
    let ZaffLp := fun w b ↦ (memLp_linearResidual hX hY w b).toLp (linearResidual X Y w b)
    ((⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, E (ZaffLp p.1 p.2)) =
      ⨅ w : EuclideanSpace ℝ (Fin n), quadrangleDeviationOfError P E (ZbarLp w)) ∧
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ E (ZaffLp p.1 p.2)) univ (wStar, bStar) ↔
        IsMinOn (fun w ↦ quadrangleDeviationOfError P E (ZbarLp w)) univ wStar ∧
          bStar ∈ quadrangleStatistic P E (ZbarLp wStar)) ∧
    (∀ wStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun w ↦ quadrangleDeviationOfError P E (ZbarLp w)) univ wStar →
        (quadrangleStatistic P E (ZbarLp wStar)).Nonempty ∧
          ∀ bStar ∈ quadrangleStatistic P E (ZbarLp wStar), E (ZaffLp wStar bStar) < ⊤) := by
  intro ZbarLp ZaffLp; let Ylp : Lp ℝ 2 P := hY.toLp Y
  have hZbar (w) : ZbarLp w = regressionResidualLp P X Ylp (fun x ↦ ⟪w, x⟫) := Lp.ext
    ((memLp_linearSlopeResidual hX hY w).coeFn_toLp.trans
      (regressionResidualLp_linearSlope_ae hX hY w).symm)
  have hZaff (w b) : ZaffLp w b = regressionResidualLp P X Ylp (fun x ↦ ⟪w, x⟫ + b) := Lp.ext
    ((memLp_linearResidual hX hY w b).coeFn_toLp.trans
      (regressionResidualLp_linear_ae hX hY w b).symm)
  have hlin := linear_regression_decomposition E hX Ylp
  refine ⟨by simp_rw [hZaff, hZbar]; exact hlin.1,
    by simp_rw [hZaff, hZbar]; exact hlin.2, fun wStar hwStar ↦ ?_⟩
  rcases hfin with ⟨⟨w₀, b₀⟩, hb₀⟩
  have hD_fin : quadrangleDeviationOfError P E (ZbarLp wStar) < ⊤ :=
    (isMinOn_univ_iff.mp hwStar w₀).trans_lt (by
      rw [hZbar, quadrangleDeviationOfError_apply]
      have hle := iInf_le (fun c : ℝ ↦
        E (regressionResidualLp P X Ylp (fun x ↦ ⟪w₀, x⟫) - Lp.const 2 P c)) b₀
      rw [← regressionResidualLp_add_const (memLp_inner hX w₀) b₀, ← hZaff] at hle
      exact hle.trans_lt hb₀)
  refine ⟨hE.quadrangleStatistic_nonempty hD_fin, fun bStar hbStar ↦ ?_⟩
  rw [mem_quadrangleStatistic_iff] at hbStar
  rw [hZaff, regressionResidualLp_add_const (memLp_inner hX wStar) bStar, ← hZbar, hbStar]
  exact hD_fin

end ErrorShapingAndLinearRegression

section ChoiceOfEpsilonRemark
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Nonnegativity of `stochEpsSVRObj P X Y ε lam w b` whenever `0 ≤ lam`. -/
theorem stochEpsSVRObj_nonneg (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    0 ≤ stochEpsSVRObj P X Y ε lam w b := by
  rw [stochEpsSVRObj_apply, vapnikErrorReal_apply]
  exact add_nonneg (integral_nonneg fun ω ↦ by rw [vapnikLoss_apply]; exact le_max_right _ _)
    (by positivity)

/-- **Remark 5 (`The choice of ε in ε-SVR`, degenerate regime via `|Y - c| ≤ ε` a.e.)**:
`(0, c)` attains `0`, is a global minimizer, `⨅ = 0`, and for `0 < lam` every minimizer has
`w* = 0` (and `|Y - b*| ≤ ε` a.e. if `Y` is integrable). -/
theorem epsSVR_degenerate_of_ae_abs_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} {ε lam : ℝ} (hlam : 0 ≤ lam)
    {c : ℝ} (hc : ∀ᵐ ω ∂P, |Y ω - c| ≤ ε) :
    stochEpsSVRObj P X Y ε lam 0 c = 0 ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (0, c) ∧
      (⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, stochEpsSVRObj P X Y ε lam p.1 p.2) = 0 ∧
      (0 < lam → ∀ pStar : EuclideanSpace ℝ (Fin n) × ℝ,
        IsMinOn (fun p ↦ stochEpsSVRObj P X Y ε lam p.1 p.2) univ pStar →
          pStar.1 = 0 ∧ (Integrable Y P → ∀ᵐ ω ∂P, |Y ω - pStar.2| ≤ ε)) := by
  have hvap0 : vapnikErrorReal P ε (linearResidual X Y 0 c) = 0 := by
    rw [vapnikErrorReal_apply]; refine integral_eq_zero_of_ae (hc.mono fun ω hω ↦ ?_)
    dsimp only
    rw [linearResidual_apply, inner_zero_left, zero_add, vapnikLoss_apply, Pi.zero_apply]
    exact max_eq_right (sub_nonpos.mpr hω)
  have hobj0 : stochEpsSVRObj P X Y ε lam 0 c = 0 := by rw [stochEpsSVRObj_apply, hvap0]; simp
  have hleast : IsLeast (range fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochEpsSVRObj P X Y ε lam p.1 p.2) 0 :=
    ⟨⟨(0, c), hobj0⟩, by rintro _ ⟨p, rfl⟩; exact stochEpsSVRObj_nonneg P X Y ε hlam p.1 p.2⟩
  refine ⟨hobj0, isMinOn_univ_iff.mpr fun p ↦
      hobj0.symm ▸ stochEpsSVRObj_nonneg P X Y ε hlam _ _,
    hleast.csInf_eq, fun hlam_pos pStar hpStar ↦ ?_⟩
  have hle : stochEpsSVRObj P X Y ε lam pStar.1 pStar.2 ≤ 0 :=
    hobj0 ▸ isMinOn_univ_iff.mp hpStar (0, c)
  have hvap_nn : 0 ≤ vapnikErrorReal P ε (linearResidual X Y pStar.1 pStar.2) := by
    rw [vapnikErrorReal_apply]; exact integral_nonneg fun ω ↦ by rw [vapnikLoss_apply]; simp
  have hreg_nn : 0 ≤ (lam / 2) * ‖pStar.1‖ ^ 2 := by positivity
  rw [stochEpsSVRObj_apply] at hle
  have hw0 : pStar.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : (lam / 2) * ‖pStar.1‖ ^ 2 = 0)).resolve_left (by linarith)))
  refine ⟨hw0, fun hY ↦ ?_⟩
  have hvap_sub : vapnikErrorReal P ε (fun ω ↦ Y ω - pStar.2) =
      vapnikErrorReal P ε (linearResidual X Y pStar.1 pStar.2) :=
    vapnikErrorReal_congr_ae_local ε (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [linearResidual_apply, hw0, inner_zero_left, zero_add])
  exact ae_abs_le_of_vapnikErrorReal_eq_zero (hY.sub (integrable_const pStar.2)) (by linarith)

/-- **Remark 5 (`The choice of ε in ε-SVR`, Eq. `(4.7)` failure `2 * ε ≥ essSup Y - essInf Y`)**:
midpoint `c = (essInf Y + essSup Y) / 2` yields `(0, c)` optimal with value `0`, and `w* = 0` for
`0 < lam`. -/
theorem epsSVR_degenerate_of_essSup_sub_essInf_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} {ε lam : ℝ} (hlam : 0 ≤ lam)
    (hspan : essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P ≤
      ((2 * ε : ℝ) : EReal)) :
    let c := ((essInf (fun ω ↦ (Y ω : EReal)) P).toReal +
      (essSup (fun ω ↦ (Y ω : EReal)) P).toReal) / 2
    (∀ᵐ ω ∂P, |Y ω - c| ≤ ε) ∧ stochEpsSVRObj P X Y ε lam 0 c = 0 ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (0, c) ∧
      (⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, stochEpsSVRObj P X Y ε lam p.1 p.2) = 0 ∧
      (0 < lam → ∀ pStar : EuclideanSpace ℝ (Fin n) × ℝ,
        IsMinOn (fun p ↦ stochEpsSVRObj P X Y ε lam p.1 p.2) univ pStar → pStar.1 = 0) :=
  let hae := ae_abs_sub_midpoint_le_of_essSup_sub_essInf_le hspan
  let ⟨h0, hmin, hinf0, huniq⟩ := epsSVR_degenerate_of_ae_abs_sub_le (X := X) hlam hae
  ⟨hae, h0, hmin, hinf0, fun hlam_pos pStar hpStar ↦ (huniq hlam_pos pStar hpStar).1⟩

/-- **Remark 5 (`The choice of ε in ε-SVR`, `(w*, b*) = (0, 0)` optimality)**: when
`ε ≥ essSup |Y|` and `0 ≤ lam`, `(0, 0)` minimizes `stochEpsSVRObj P X Y ε lam` with value `0`. -/
theorem epsSVR_zero_optimal_of_essSup_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} {ε lam : ℝ} (hlam : 0 ≤ lam)
    (habs : essSup (fun ω ↦ ((|Y ω| : ℝ) : EReal)) P ≤ (ε : EReal)) :
    stochEpsSVRObj P X Y ε lam 0 0 = 0 ∧ IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochEpsSVRObj P X Y ε lam p.1 p.2) univ (0, 0) :=
  let ⟨h0, hmin, _⟩ := epsSVR_degenerate_of_ae_abs_sub_le (X := X) hlam
    ((essSup_le_coe_iff_local.mp habs).mono fun ω hω ↦ by simpa only [sub_zero] using hω)
  ⟨h0, hmin⟩

/-- **Non-degeneracy / converse of Remark 5 (Eqs. `(4.6)–(4.7)`)**: vanishing of
`stochEpsSVRObj` implies `|Z(w, b)| ≤ ε` a.e., `essSup - essInf ≤ 2 * ε`, and `w = 0` for
`lam > 0`; at `w = 0`, `stochEpsSVRObj P X Y ε lam 0 c = 0` iff `|Y - c| ≤ ε` a.e. -/
theorem ae_abs_sub_le_of_stochEpsSVRObj_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hY : Integrable Y P)
    {ε lam : ℝ} (hlam : 0 ≤ lam) :
    (Integrable X P → ∀ (w : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      stochEpsSVRObj P X Y ε lam w b = 0 →
        (∀ᵐ ω ∂P, |linearResidual X Y w b ω| ≤ ε) ∧
          essSup (fun ω ↦ (linearResidual X Y w b ω : EReal)) P -
            essInf (fun ω ↦ (linearResidual X Y w b ω : EReal)) P ≤ ((2 * ε : ℝ) : EReal) ∧
          (0 < lam → w = 0)) ∧
    (∀ c : ℝ, stochEpsSVRObj P X Y ε lam 0 c = 0 ↔ ∀ᵐ ω ∂P, |Y ω - c| ≤ ε) ∧
    (∀ c : ℝ, stochEpsSVRObj P X Y ε lam 0 c = 0 →
      0 ≤ ε ∧ essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P ≤
        ((2 * ε : ℝ) : EReal)) := by
  have h0_iff_c (c : ℝ) : stochEpsSVRObj P X Y ε lam 0 c = 0 ↔ ∀ᵐ ω ∂P, |Y ω - c| ≤ ε :=
    ⟨fun h0 ↦ by
      rw [stochEpsSVRObj_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h0
      exact ae_abs_le_of_vapnikErrorReal_eq_zero (hY.sub (integrable_const c))
        ((vapnikErrorReal_congr_ae_local ε (Eventually.of_forall fun ω ↦ by
          simp [linearResidual_apply])).trans h0),
     fun hae ↦ (epsSVR_degenerate_of_ae_abs_sub_le hlam hae).1⟩
  refine ⟨fun hX w b h0 ↦ ?_, h0_iff_c, fun c h0 ↦ ?_⟩
  · have hvap_nn : 0 ≤ vapnikErrorReal P ε (linearResidual X Y w b) := by
      rw [vapnikErrorReal_apply]; exact integral_nonneg fun ω ↦ by rw [vapnikLoss_apply]; simp
    have hreg_nn : 0 ≤ (lam / 2) * ‖w‖ ^ 2 := by positivity
    rw [stochEpsSVRObj_apply] at h0
    have hae := ae_abs_le_of_vapnikErrorReal_eq_zero (integrable_linearResidual hX hY w b)
      (by linarith)
    exact ⟨hae, essSup_sub_essInf_le_of_ae_abs_sub_le (Z := linearResidual X Y w b) (c := 0)
      (hae.mono fun ω hω ↦ by simpa only [sub_zero] using hω), fun hlam_pos ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by linarith : (lam / 2) * ‖w‖ ^ 2 = 0)).resolve_left (by linarith)))⟩
  · have hae := (h0_iff_c c).mp h0; rcases hae.exists with ⟨ω, hω⟩
    exact ⟨(abs_nonneg _).trans hω, essSup_sub_essInf_le_of_ae_abs_sub_le hae⟩

/-- **Strict positivity under Remark 5, Eq. `(4.7)`**: when
`2 * ε < essSup Y - essInf Y` and `0 ≤ lam`, `stochEpsSVRObj P X Y ε lam 0 c > 0` for all `c`,
and for `0 < lam` with integrable `X, Y`, the global infimum is strictly positive. -/
theorem pos_stochEpsSVRObj_zero_slope_of_lt_essSup_sub_essInf {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hY : Integrable Y P) {ε lam : ℝ} (hlam : 0 ≤ lam)
    (hspan : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P) :
    (∀ c : ℝ, 0 < stochEpsSVRObj P X Y ε lam 0 c) ∧
      (0 < lam → Integrable X P →
        0 < ⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, stochEpsSVRObj P X Y ε lam p.1 p.2) := by
  have hconv := ae_abs_sub_le_of_stochEpsSVRObj_eq_zero (X := X) hY (ε := ε) hlam
  have hpos_c (c : ℝ) : 0 < stochEpsSVRObj P X Y ε lam 0 c :=
    lt_of_le_of_ne (stochEpsSVRObj_nonneg P X Y ε hlam 0 c) fun h0 ↦
      hspan.not_ge (hconv.2.2 c h0.symm).2
  refine ⟨hpos_c, fun hlam_pos hX ↦ ?_⟩
  obtain ⟨pStar, hpStar⟩ := exists_isMinOn_stochEpsSVRObj hX hY ε hlam_pos
  rw [le_antisymm (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact stochEpsSVRObj_nonneg P X Y ε hlam _ _⟩
      pStar) (le_ciInf fun p ↦ isMinOn_univ_iff.mp hpStar p)]
  refine lt_of_le_of_ne (stochEpsSVRObj_nonneg P X Y ε hlam pStar.1 pStar.2) fun h0 ↦ ?_
  have hw0 := (hconv.1 hX pStar.1 pStar.2 h0.symm).2.2 hlam_pos
  rw [hw0] at h0; exact (hpos_c pStar.2).ne h0

/-- **Exact zero-optimum characterization for `ε`-SVR (Remark 5, Eq. `(4.7)`)**: for integrable
`X, Y` and `0 < lam`, the global minimum of `stochEpsSVRObj P X Y ε lam` is `0` iff
`essSup Y - essInf Y ≤ 2 * ε`. -/
theorem epsSVR_eq_zero_iff_essSup_sub_essInf_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {ε lam : ℝ} (hlam : 0 < lam) :
    (⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, stochEpsSVRObj P X Y ε lam p.1 p.2) = 0 ↔
      essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P ≤
        ((2 * ε : ℝ) : EReal) := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦
    (epsSVR_degenerate_of_essSup_sub_essInf_le (X := X) hlam.le hle).2.2.2.1⟩
  by_contra hlt
  push Not at hlt
  exact (pos_stochEpsSVRObj_zero_slope_of_lt_essSup_sub_essInf (X := X) hY hlam.le
    hlt).2 hlam hX |>.ne' h0

end ChoiceOfEpsilonRemark

section DecompositionOfSVR
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- **Corollary 4.5 (`\label{error shap coroll}`(i), Eq. `(4.8)` — `ν`-SVR Decomposition)**:
for `α ∈ [0, 1)`, `0 ≤ lam`, `X, Y ∈ L²(P)`, `(w*, b*)` minimizes `stochNuSVRObj` iff `w*`
minimizes `cvarNormDeviationReal P α (Z̄ w) + (lam / 2) * ‖w‖^2` and `b* ∈ cvarNormStatistic`,
equivalently via `quadrangleDeviationOfError`/`quadrangleStatistic`, with equal optimal values. -/
theorem nuSVR_decomposition {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    let Zbar := linearSlopeResidual X Y
    let ZbarLp := fun w ↦ regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫)
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochNuSVRObj P X Y α lam p.1 p.2) univ (wStar, bStar) ↔
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
            cvarNormDeviationReal P α (Zbar w) + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
          bStar ∈ cvarNormStatistic P α (Zbar wStar)) ∧
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochNuSVRObj P X Y α lam p.1 p.2) univ (wStar, bStar) ↔
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
            quadrangleDeviationOfError P (cvarNormError P α) (ZbarLp w) +
              (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) univ wStar ∧
          bStar ∈ quadrangleStatistic P (cvarNormError P α) (ZbarLp wStar)) ∧
    ((⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, stochNuSVRObj P X Y α lam p.1 p.2) =
      ⨅ w : EuclideanSpace ℝ (Fin n),
        (cvarNormDeviationReal P α (Zbar w) + (lam / 2) * ‖w‖ ^ 2)) := by
  intro Zbar ZbarLp; let Ylp : Lp ℝ 2 P := hY.toLp Y
  let R : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (lam / 2) * ‖w‖ ^ 2
  have hE_eq (w b) : ((stochNuSVRObj P X Y α lam w b : ℝ) : EReal) =
      cvarNormError P α (regressionResidualLp P X Ylp (fun x ↦ ⟪w, x⟫ + b)) + (R w : EReal) := by
    rw [stochNuSVRObj_apply, EReal.coe_add]; congr 1
    rw [cvarNormError_apply, cvarNorm_apply, cvarNorm_apply]; congr 2
    exact rvExpectedShortfall_congr_ae
      ((regressionResidualLp_linear_ae hX hY w b).symm.mono fun _ ↦ congrArg abs)
  have hD_eq (w) : ((cvarNormDeviationReal P α (Zbar w) + R w : ℝ) : EReal) =
      quadrangleDeviationOfError P (cvarNormError P α) (ZbarLp w) + (R w : EReal) := by
    rw [EReal.coe_add]; congr 1
    rw [quadrangleDeviationOfError_cvarNormError P hα (ZbarLp w), cvarNormDeviation_apply]; congr 1
    exact cvarNormDeviationReal_congr_ae_local α (regressionResidualLp_linearSlope_ae hX hY w).symm
  have hS_eq (w) : cvarNormStatistic P α (Zbar w) =
      quadrangleStatistic P (cvarNormError P α) (ZbarLp w) := by
    rw [quadrangleStatistic_cvarNormError_eq P hα (ZbarLp w)]; ext c; dsimp only [Zbar, ZbarLp]
    simp only [mem_cvarNormStatistic_iff, rvQuantileInterval_def,
      Measure.map_congr (regressionResidualLp_linearSlope_ae hX hY w).symm]
  have haff := affine_error_shaping_decomposition (cvarNormError P α) R hX Ylp
  have hlp (wStar bStar) :=
    (show IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochNuSVRObj P X Y α lam p.1 p.2) univ (wStar, bStar) ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        cvarNormError P α (regressionResidualLp P X Ylp (fun x ↦ ⟪p.1, x⟫ + p.2)) +
          (R p.1 : EReal)) univ (wStar, bStar) by
      simp only [isMinOn_univ_iff, ← hE_eq, EReal.coe_le_coe_iff]).trans
      (show _ ↔ IsMinOn (fun w ↦ quadrangleDeviationOfError P (cvarNormError P α) (ZbarLp w) +
          (R w : EReal)) univ wStar ∧
        bStar ∈ quadrangleStatistic P (cvarNormError P α) (ZbarLp wStar) from haff.2 wStar bStar)
  have hne (w) : (cvarNormStatistic P α (Zbar w)).Nonempty := by
    rw [hS_eq w]; exact (isRegularErrorMeasure_cvarNormError P hα).quadrangleStatistic_nonempty
      (by rw [quadrangleDeviationOfError_cvarNormError P hα (ZbarLp w), cvarNormDeviation_apply]
          exact EReal.coe_lt_top _)
  refine ⟨fun wStar bStar ↦ (hlp wStar bStar).trans
      (by simp only [isMinOn_univ_iff, ← hD_eq, EReal.coe_le_coe_iff, hS_eq wStar, R]), hlp,
    iInf_prod_eq_of_section_min (fun w b ↦ stochNuSVRObj P X Y α lam w b)
    (fun w ↦ cvarNormDeviationReal P α (Zbar w) + R w)
    (fun w ↦ let ⟨b, hb⟩ := hne w
      have hZw := (memLp_linearSlopeResidual hX hY w).integrable one_le_two
      by dsimp only [Zbar]; rw [← (cvarNorm_sub_eq_cvarNormDeviationReal_iff P hα hZw).mpr hb]
         exact add_nonneg (cvarNorm_nonneg_local hα (hZw.sub (integrable_const b))) (by positivity))
    (fun w b ↦ by
      have hle := cvarNormDeviationReal_le_cvarNorm_sub P hα
        ((memLp_linearSlopeResidual hX hY w).integrable one_le_two) b
      rw [stochNuSVRObj_apply, linearResidual_eq_slope_sub]; dsimp only [Zbar, R]; linarith)
    (fun w ↦ let ⟨b, hb⟩ := hne w; ⟨b, by
      rw [stochNuSVRObj_apply, linearResidual_eq_slope_sub,
        (cvarNorm_sub_eq_cvarNormDeviationReal_iff P hα
          ((memLp_linearSlopeResidual hX hY w).integrable one_le_two)).mpr hb]⟩)⟩

private lemma vapnikStatistic_nonempty_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Lp ℝ 2 P) : (vapnikStatistic P ε Z).Nonempty := by
  have hdev_nn : 0 ≤ vapnikDeviation P ε Z := by
    rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]
    refine le_iInf fun c ↦ ?_; rw [vapnikError_apply, EReal.coe_nonneg, vapnikErrorReal_apply]
    exact integral_nonneg fun ω ↦ by rw [vapnikLoss_apply]; exact le_max_right _ _
  by_cases hspan : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ ((Z : Ω → ℝ) ω : EReal)) P -
        essInf (fun ω ↦ ((Z : Ω → ℝ) ω : EReal)) P
  · obtain ⟨α, hα⟩ := vapnikAlphaSet_nonempty P hε Z hspan
    rw [(vapnikQuadrangle_of_mem_alphaSet P hε Z hα).2.2]
    rcases mem_vapnikAlphaSet_iff.mp hα with ⟨_, u, hu, v, hv, huv⟩
    exact ⟨(u + v) / 2, mem_vapnikShiftedQuantileStatistic_iff.mpr
      ⟨by rwa [show (u + v) / 2 - ε = v by linarith],
       by rwa [show (u + v) / 2 + ε = u by linarith]⟩⟩
  · push Not at hspan
    let c := ((essInf (fun ω ↦ ((Z : Ω → ℝ) ω : EReal)) P).toReal +
      (essSup (fun ω ↦ ((Z : Ω → ℝ) ω : EReal)) P).toReal) / 2
    have hae_lp : ∀ᵐ ω ∂P, |((Z - Lp.const 2 P c : Lp ℝ 2 P) : Ω → ℝ) ω| ≤ ε := by
      filter_upwards [Lp.coeFn_sub Z (Lp.const 2 P c), Lp.coeFn_const 2 P c,
        ae_abs_sub_midpoint_le_of_essSup_sub_essInf_le hspan] with ω hsub hc hle
      rwa [hsub, Pi.sub_apply, hc, Function.const_apply]
    refine ⟨c, ?_⟩
    rw [mem_vapnikStatistic_iff, mem_quadrangleStatistic_iff, ← vapnikDeviation_apply]
    exact le_antisymm (by rw [vapnikError_eq_zero_of_ae_abs_le P hae_lp]; exact hdev_nn)
      (by rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]; exact iInf_le _ c)

private lemma vapnikStatistic_eq_iUnion_of_nonempty {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Lp ℝ 2 P)
    (hne : (vapnikAlphaSet P ε (Z : Ω → ℝ)).Nonempty) :
    vapnikStatistic P ε Z =
      ⋃ α ∈ vapnikAlphaSet P ε (Z : Ω → ℝ),
        vapnikShiftedQuantileStatistic P ε α (Z : Ω → ℝ) := by
  obtain ⟨α₀, hα₀⟩ := hne; ext c; rw [mem_iUnion₂]
  exact ⟨fun hc ↦ ⟨α₀, hα₀, (vapnikQuadrangle_of_mem_alphaSet P hε Z hα₀).2.2 ▸ hc⟩,
    fun ⟨α, hα, hc⟩ ↦ (vapnikQuadrangle_of_mem_alphaSet P hε Z hα).2.2.symm ▸ hc⟩

/-- **Corollary 4.5 (`\label{error shap coroll}`(ii), Eq. `(4.9)` — `ε`-SVR Decomposition,
unconditional `0 ≤ ε`)**: since `vapnikError P ε` fails `(E4)` for `ε > 0`, this decomposition
uses `vapnikDeviation P ε` and `vapnikStatistic P ε` directly for all `0 ≤ ε` and `0 ≤ lam`. -/
theorem epsSVR_decomposition {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ} (hlam : 0 ≤ lam) :
    let ZbarLp := fun w ↦ regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫)
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) ↔
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
            (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
          bStar ∈ vapnikStatistic P ε (ZbarLp wStar)) ∧
    (∀ wStar bStar,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) ↔
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
            vapnikDeviation P ε (ZbarLp w) + (((lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) univ wStar ∧
          bStar ∈ vapnikStatistic P ε (ZbarLp wStar)) ∧
    ((⨅ p : EuclideanSpace ℝ (Fin n) × ℝ, stochEpsSVRObj P X Y ε lam p.1 p.2) =
      ⨅ w : EuclideanSpace ℝ (Fin n),
        ((vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2)) := by
  intro ZbarLp; let Ylp : Lp ℝ 2 P := hY.toLp Y
  let R : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (lam / 2) * ‖w‖ ^ 2
  have hE_eq (w b) : ((stochEpsSVRObj P X Y ε lam w b : ℝ) : EReal) =
      vapnikError P ε (regressionResidualLp P X Ylp (fun x ↦ ⟪w, x⟫ + b)) + (R w : EReal) := by
    rw [stochEpsSVRObj_apply, EReal.coe_add]; congr 1; rw [vapnikError_apply]; congr 1
    exact vapnikErrorReal_congr_ae_local ε (regressionResidualLp_linear_ae hX hY w b).symm
  have hdev_nn (w) : 0 ≤ vapnikDeviation P ε (ZbarLp w) := by
    rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]
    refine le_iInf fun c ↦ ?_; rw [vapnikError_apply, EReal.coe_nonneg, vapnikErrorReal_apply]
    exact integral_nonneg fun ω ↦ by rw [vapnikLoss_apply]; exact le_max_right _ _
  have hdev_coe (w) : ((vapnikDeviation P ε (ZbarLp w)).toReal : EReal) =
      vapnikDeviation P ε (ZbarLp w) := EReal.coe_toReal (ne_top_of_le_ne_top
    (EReal.coe_ne_top (vapnikErrorReal P ε (ZbarLp w : Ω → ℝ))) (by
      rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]
      exact (iInf_le (fun c : ℝ ↦ vapnikError P ε (ZbarLp w - Lp.const 2 P c)) 0).trans_eq
        (by simp [vapnikError_apply])))
    (ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hdev_nn w)))
  have haff := affine_error_shaping_decomposition (vapnikError P ε) R hX Ylp
  have hereal (wStar bStar) :=
    (show IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        vapnikError P ε (regressionResidualLp P X Ylp (fun x ↦ ⟪p.1, x⟫ + p.2)) + (R p.1 : EReal))
        univ (wStar, bStar) by simp only [isMinOn_univ_iff, ← hE_eq, EReal.coe_le_coe_iff]).trans
      (show _ ↔ IsMinOn (fun w ↦ vapnikDeviation P ε (ZbarLp w) + (R w : EReal)) univ wStar ∧
          bStar ∈ vapnikStatistic P ε (ZbarLp wStar) by
        simpa only [vapnikDeviation_apply, vapnikStatistic_def] using haff.2 wStar bStar)
  have hne (w) : (vapnikStatistic P ε (ZbarLp w)).Nonempty :=
    vapnikStatistic_nonempty_of_nonneg hε (ZbarLp w)
  refine ⟨fun wStar bStar ↦ (hereal wStar bStar).trans
      (by simp only [isMinOn_univ_iff, ← EReal.coe_le_coe_iff, EReal.coe_add, hdev_coe, R]),
    hereal, iInf_prod_eq_of_section_min (fun w b ↦ stochEpsSVRObj P X Y ε lam w b)
    (fun w ↦ (vapnikDeviation P ε (ZbarLp w)).toReal + R w)
    (fun w ↦ add_nonneg (EReal.toReal_nonneg (hdev_nn w)) (by positivity))
    (fun w b ↦ by
      have hle_e : ((vapnikDeviation P ε (ZbarLp w)).toReal + R w : EReal) ≤
          ((stochEpsSVRObj P X Y ε lam w b : ℝ) : EReal) := by
        rw [hdev_coe, hE_eq w b, regressionResidualLp_add_const (memLp_inner hX w) b,
          vapnikDeviation_apply, quadrangleDeviationOfError_apply]; dsimp only [ZbarLp, Ylp]
        exact add_le_add (iInf_le (fun c : ℝ ↦ vapnikError P ε (ZbarLp w - Lp.const 2 P c)) b)
          le_rfl
      rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hle_e)
    (fun w ↦ let ⟨b, hb⟩ := hne w; ⟨b, by
      rw [mem_vapnikStatistic_iff, mem_quadrangleStatistic_iff, ← vapnikDeviation_apply] at hb
      rw [← EReal.coe_eq_coe_iff, hE_eq w b, regressionResidualLp_add_const (memLp_inner hX w) b,
        hb, EReal.coe_add, hdev_coe]⟩)⟩

/-- **Corollary 4.5 (`\label{error shap coroll}`(ii), Eq. `(4.9)` — Quantile Symmetric Average
Quadrangle at `α ∈ vapnikAlphaSet P ε (Z̄(w*))`)**: connects `vapnikDeviation`/`vapnikStatistic`
to `cvarNormDeviationReal P α (Z̄(w*)) - (1 - α) * ε` and `vapnikShiftedQuantileStatistic`. -/
theorem epsSVR_decomposition_of_mem_alphaSet {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ} (hlam : 0 ≤ lam)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ} {α : ℝ}
    (hα : α ∈ vapnikAlphaSet P ε (linearSlopeResidual X Y wStar)) :
    let Zbar := linearSlopeResidual X Y
    let ZbarLp := fun w ↦ regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫)
    vapnikDeviation P ε (ZbarLp wStar) =
        ((cvarNormDeviationReal P α (Zbar wStar) - (1 - α) * ε : ℝ) : EReal) ∧
      (vapnikDeviation P ε (ZbarLp wStar)).toReal =
        cvarNormDeviationReal P α (Zbar wStar) - (1 - α) * ε ∧
      vapnikStatistic P ε (ZbarLp wStar) = vapnikShiftedQuantileStatistic P ε α (Zbar wStar) ∧
      (IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) ↔
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
            (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
          bStar ∈ vapnikShiftedQuantileStatistic P ε α (Zbar wStar)) := by
  intro Zbar ZbarLp; have hae := regressionResidualLp_linearSlope_ae hX hY wStar
  have hq := vapnikQuadrangle_of_mem_alphaSet P hε (ZbarLp wStar)
    (by dsimp only [ZbarLp]; rwa [vapnikAlphaSet_congr_ae_local ε hae])
  have hdev : vapnikDeviation P ε (ZbarLp wStar) =
      ((cvarNormDeviationReal P α (Zbar wStar) - (1 - α) * ε : ℝ) : EReal) := by
    rw [hq.1, cvarNormDeviationReal_congr_ae_local α hae]
  have hstat : vapnikStatistic P ε (ZbarLp wStar) =
      vapnikShiftedQuantileStatistic P ε α (Zbar wStar) := by
    rw [hq.2.2, vapnikShiftedQuantileStatistic_congr_ae_local ε α hae]
  refine ⟨hdev, by rw [hdev, EReal.toReal_coe], hstat, ?_⟩
  rw [(epsSVR_decomposition hX hY hε hlam).1 wStar bStar, hstat]

/-- **Corollary 4.5 (`\label{error shap coroll}`(ii), Eq. `(4.9)` — Range-Condition
Characterization)**: for `0 < lam`, `0 ≤ ε`, and `2 * ε < essSup Y - essInf Y`, `(w*, b*)`
minimizes `stochEpsSVRObj` iff `w*` minimizes `(vapnikDeviation P ε (Z̄_Lp w)).toReal + (lam / 2) *
‖w‖^2` and `b* ∈ ⋃ α ∈ vapnikAlphaSet P ε (Z̄(w*)), vapnikShiftedQuantileStatistic P ε α (Z̄(w*))`;
moreover, at every minimizer `w*` of the deviation problem, `vapnikAlphaSet P ε (Z̄(w*))` is
nonempty and `vapnikStatistic P ε (Z̄_Lp w*)` equals that union. -/
theorem epsSVR_decomposition_of_lt_essSup_sub_essInf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ} (hlam : 0 < lam)
    (hspanY : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ} :
    let Zbar := linearSlopeResidual X Y
    let ZbarLp := fun w ↦ regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫)
    (IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) ↔
      IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
          (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
        bStar ∈ ⋃ α ∈ vapnikAlphaSet P ε (Zbar wStar),
          vapnikShiftedQuantileStatistic P ε α (Zbar wStar)) ∧
    (IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
        (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar →
      (vapnikAlphaSet P ε (Zbar wStar)).Nonempty ∧
        vapnikStatistic P ε (ZbarLp wStar) =
          ⋃ α ∈ vapnikAlphaSet P ε (Zbar wStar),
            vapnikShiftedQuantileStatistic P ε α (Zbar wStar)) := by
  intro Zbar ZbarLp
  have hae := regressionResidualLp_linearSlope_ae hX hY wStar
  have heq_of_ne (hne : (vapnikAlphaSet P ε (Zbar wStar)).Nonempty) :
      vapnikStatistic P ε (ZbarLp wStar) =
        ⋃ α ∈ vapnikAlphaSet P ε (Zbar wStar),
          vapnikShiftedQuantileStatistic P ε α (Zbar wStar) := by
    have hne' : (vapnikAlphaSet P ε (ZbarLp wStar : Ω → ℝ)).Nonempty := by
      rwa [vapnikAlphaSet_congr_ae_local ε hae]
    rw [vapnikStatistic_eq_iUnion_of_nonempty hε (ZbarLp wStar) hne',
      vapnikAlphaSet_congr_ae_local ε hae]
    exact iUnion_congr fun α ↦ iUnion_congr fun _ ↦
      vapnikShiftedQuantileStatistic_congr_ae_local ε α hae
  have hmin_imp (hmin_w : IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
        (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar) :
      (vapnikAlphaSet P ε (Zbar wStar)).Nonempty ∧
        vapnikStatistic P ε (ZbarLp wStar) =
          ⋃ α ∈ vapnikAlphaSet P ε (Zbar wStar),
            vapnikShiftedQuantileStatistic P ε α (Zbar wStar) := by
    obtain ⟨b₀, hb₀⟩ := vapnikStatistic_nonempty_of_nonneg hε (ZbarLp wStar)
    have heps_min : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, b₀) :=
      ((epsSVR_decomposition hX hY hε hlam.le).1 wStar b₀).mpr ⟨hmin_w, hb₀⟩
    have hX1 : Integrable X P := hX.integrable one_le_two
    have hY1 : Integrable Y P := hY.integrable one_le_two
    obtain ⟨αStar, hα_mem, hα_Ico, _, hnu_min⟩ :=
      epsSVR_imp_nuSVR_of_lt_essSup_sub_essInf hX1 hY1 ε hlam hspanY heps_min
    have hb₀_cvar : b₀ ∈ cvarNormStatistic P αStar (Zbar wStar) :=
      (((nuSVR_decomposition hX hY hα_Ico hlam.le).1 wStar b₀).mp hnu_min).2
    have hZw1 : Integrable (Zbar wStar) P :=
      (memLp_linearSlopeResidual hX hY wStar).integrable one_le_two
    have hcvar_eq : cvarNorm P αStar (linearResidual X Y wStar b₀) =
        cvarNormDeviationReal P αStar (Zbar wStar) := by
      rw [linearResidual_eq_slope_sub]
      exact (cvarNorm_sub_eq_cvarNormDeviationReal_iff P hα_Ico hZw1).mpr hb₀_cvar
    have hZ₀ : Integrable (linearResidual X Y wStar b₀) P :=
      integrable_linearResidual hX1 hY1 wStar b₀
    let μ₀ := P.map (fun ω ↦ |linearResidual X Y wStar b₀ ω|)
    have _ : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff hZ₀.abs.aemeasurable).mpr ‹_›
    have hα_μ : αStar ∈ Icc (μ₀.real (Iio ε)) (cdf μ₀ ε) := by
      have hleft : μ₀.real (Iio ε) = P.real {ω | |linearResidual X Y wStar b₀ ω| < ε} := by
        simp only [μ₀, Measure.real,
          Measure.map_apply_of_aemeasurable hZ₀.abs.aemeasurable measurableSet_Iio]
        rfl
      have hright : cdf μ₀ ε = P.real {ω | |linearResidual X Y wStar b₀ ω| ≤ ε} := by
        rw [cdf_eq_real]
        simp only [μ₀, Measure.real,
          Measure.map_apply_of_aemeasurable hZ₀.abs.aemeasurable measurableSet_Iic]
        rfl
      rwa [hleft, hright]
    have hvap_eq : vapnikErrorReal P ε (fun ω ↦ Zbar wStar ω - b₀) =
        cvarNormDeviationReal P αStar (Zbar wStar) - (1 - αStar) * ε := by
      have hsub_eq := (one_sub_mul_expectedShortfall_sub_eq_iff (integrable_id_map_abs hZ₀)
        ⟨hα_Ico.1, hα_Ico.2.le⟩ (x := ε)).mpr hα_μ
      rw [← vapnikErrorReal_eq_integral_map hZ₀ ε] at hsub_eq
      have hcvar_es : (1 - αStar) * expectedShortfall μ₀ αStar =
          cvarNorm P αStar (linearResidual X Y wStar b₀) := by
        rw [cvarNorm_apply, rvExpectedShortfall_apply]
      have hvap_slope : vapnikErrorReal P ε (fun ω ↦ Zbar wStar ω - b₀) =
          vapnikErrorReal P ε (linearResidual X Y wStar b₀) := by
        rw [linearResidual_eq_slope_sub]
      linarith
    have hb₀_shift : b₀ ∈ vapnikShiftedQuantileStatistic P ε αStar (Zbar wStar) :=
      (vapnikErrorReal_sub_const_eq_of_nonneg P hα_Ico hε hZw1).mp hvap_eq
    rcases mem_vapnikShiftedQuantileStatistic_iff.mp hb₀_shift with ⟨hlo, hhi⟩
    have hne : (vapnikAlphaSet P ε (Zbar wStar)).Nonempty :=
      ⟨αStar, mem_vapnikAlphaSet_iff.mpr ⟨hα_Ico, b₀ + ε, hhi, b₀ - ε, hlo, by ring⟩⟩
    exact ⟨hne, heq_of_ne hne⟩
  refine ⟨?_, hmin_imp⟩
  have hdec := (epsSVR_decomposition hX hY hε hlam.le).1 wStar bStar
  refine ⟨fun hmin ↦ ?_, fun ⟨hmin_w, hbStar⟩ ↦ ?_⟩
  · obtain ⟨hmin_w, hbStar⟩ := hdec.mp hmin
    exact ⟨hmin_w, (hmin_imp hmin_w).2 ▸ hbStar⟩
  · obtain ⟨α, hα, _⟩ := mem_iUnion₂.mp hbStar
    exact hdec.mpr ⟨hmin_w, (heq_of_ne ⟨α, hα⟩).symm ▸ hbStar⟩

end DecompositionOfSVR

section Witness
open scoped RealInnerProductSpace

/-- **Concrete `Fin 3` non-trivial SVR decomposition witness**: on `uniformOn univ` with
`X = ![0, 1, 3] • e₀`, `Y = ![0, 3, 8]`, `α = 1 / 3`, `ε = 1 / 2`, `lam = 1 / 2`,
`(w*, b*) = (2 • e₀, 1)` satisfies `w* ≠ 0`, `2 * ε < essSup Y - essInf Y`,
`2 * ε < essSup Z̄(w*) - essInf Z̄(w*)`, both parts of Corollary 4.5 (`\label{error shap coroll}`,
Eqs. `(4.8)–(4.9)`), `α ∈ vapnikAlphaSet`, and `b* ∈ vapnikShiftedQuantileStatistic`. -/
theorem exists_nontrivial_svr_decomposition_witness :
    let P : Measure (Fin 3) := uniformOn (univ : Set (Fin 3))
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let X : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (![(0 : ℝ), 1, 3] i) • e₀
    let Y : Fin 3 → ℝ := ![0, 3, 8]; let α : ℝ := 1 / 3; let ε : ℝ := 1 / 2; let lam : ℝ := 1 / 2
    let wStar : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀; let bStar : ℝ := 1
    let hY : MemLp Y 2 P := MemLp.of_discrete; let Zbar := linearSlopeResidual X Y
    let ZbarLp := fun w ↦ regressionResidualLp P X (hY.toLp Y) (fun x ↦ ⟪w, x⟫)
    wStar ≠ 0 ∧ α ∈ Ico (0 : ℝ) 1 ∧ 0 ≤ ε ∧ 0 < lam ∧
      ((2 * ε : ℝ) : EReal) <
        essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P ∧
      ((2 * ε : ℝ) : EReal) <
        essSup (fun i ↦ (Zbar wStar i : EReal)) P -
          essInf (fun i ↦ (Zbar wStar i : EReal)) P ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        stochNuSVRObj P X Y α lam p.1 p.2) univ (wStar, bStar) ∧
      IsMinOn (fun w : EuclideanSpace ℝ (Fin 1) ↦
        cvarNormDeviationReal P α (Zbar w) + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
      bStar ∈ cvarNormStatistic P α (Zbar wStar) ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) ∧
      IsMinOn (fun w : EuclideanSpace ℝ (Fin 1) ↦
        (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
      bStar ∈ vapnikStatistic P ε (ZbarLp wStar) ∧
      α ∈ vapnikAlphaSet P ε (Zbar wStar) ∧
      bStar ∈ vapnikShiftedQuantileStatistic P ε α (Zbar wStar) := by
  classical
  intro P e₀ X Y α ε lam wStar bStar hY Zbar ZbarLp
  let _ : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let hX : MemLp X 2 P := MemLp.of_discrete
  have hα_eq : α = 1 / 3 := rfl; have hε_eq : ε = 1 / 2 := rfl; have hlam_eq : lam = 1 / 2 := rfl
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₀, dotProduct]
    nlinarith [norm_nonneg e₀]
  have hw_ne : wStar ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    rw [show wStar = (2 : ℝ) • e₀ from rfl, norm_smul, he₀, Real.norm_of_nonneg (by norm_num),
      norm_zero] at hn; norm_num at hn
  have hw_sq : ‖wStar‖ ^ 2 = 4 := by
    rw [show wStar = (2 : ℝ) • e₀ from rfl, norm_smul, he₀, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hnorm_ge (w : EuclideanSpace ℝ (Fin 1)) : ⟪w, e₀⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm w e₀; rw [he₀, mul_one] at hcs
    nlinarith [sq_abs ⟪w, e₀⟫, abs_nonneg ⟪w, e₀⟫]
  have hP_sing (i : Fin 3) : P {i} ≠ 0 := by
    rw [show P = uniformOn (univ : Set (Fin 3)) from rfl, ProbabilityTheory.uniformOn_univ,
      Fintype.card_fin, Measure.count_singleton]; simp
  have hess_span (f : Fin 3 → ℝ) (i₀ i₁ : Fin 3) (a b : ℝ) (hi₀ : f i₀ = a) (hi₁ : f i₁ = b)
      (hlt : ((2 * ε : ℝ) : EReal) < (b : EReal) - (a : EReal)) : ((2 * ε : ℝ) : EReal) <
        essSup (fun i ↦ (f i : EReal)) P - essInf (fun i ↦ (f i : EReal)) P :=
    hlt.trans_le (EReal.sub_le_sub
      (by by_contra h'; push Not at h'; exact hP_sing i₁ (measure_mono_null
        (singleton_subset_iff.mpr (by simp [hi₁])) (ae_iff.mp ((ae_le_essSup
          (f := fun i ↦ (f i : EReal)) (μ := P)).mono fun _ hi ↦ hi.trans_lt h'))))
      (by by_contra h'; push Not at h'; exact hP_sing i₀ (measure_mono_null
        (singleton_subset_iff.mpr (by simp [hi₀])) (ae_iff.mp ((ae_essInf_le
          (f := fun i ↦ (f i : EReal)) (μ := P)).mono fun _ hi ↦ h'.trans_le hi)))))
  have hZbar_star (i : Fin 3) : Zbar wStar i = (i : ℝ) := by
    fin_cases i <;> simp [Zbar, linearSlopeResidual_apply, X, Y, wStar, inner_smul_left,
      inner_smul_right, he₀] <;> norm_num
  have hvap_eval (t : ℝ) (Z : Fin 3 → ℝ) : vapnikErrorReal P t Z =
      (1 / 3 : ℝ) * (max (|Z 0| - t) 0 + max (|Z 1| - t) 0 + max (|Z 2| - t) 0) := by
    rw [vapnikErrorReal_apply, show P = uniformOn (univ : Set (Fin 3)) from rfl,
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_three,
      smul_eq_mul, one_div]; simp [vapnikLoss_apply, add_assoc]
  have hz_star (i : Fin 3) : linearResidual X Y wStar bStar i = (i : ℝ) - 1 := by
    dsimp only [Zbar] at hZbar_star; rw [linearResidual_eq_slope_sub]; dsimp only; rw [hZbar_star i]
  have hvap_lb (t : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) :
      (1 / 3 : ℝ) * (8 - 3 * ⟪w, e₀⟫ - 2 * t) ≤ vapnikErrorReal P t (linearResidual X Y w b) := by
    let z := linearResidual X Y w b
    have hz0 : -z 0 - t ≤ max (|z 0| - t) 0 := (sub_le_sub_right (neg_le_abs _) t).trans
      (le_max_left _ _)
    have hz2 : z 2 - t ≤ max (|z 2| - t) 0 := (sub_le_sub_right (le_abs_self _) t).trans
      (le_max_left _ _)
    have hd : z 2 - z 0 = 8 - 3 * ⟪w, e₀⟫ := by
      simp [z, linearResidual_apply, X, Y, inner_smul_right]; ring
    rw [hvap_eval]; linarith [le_max_right (|z 1| - t) 0]
  have hnu_min : IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      stochNuSVRObj P X Y α lam p.1 p.2) univ (wStar, bStar) := by
    rw [isMinOn_univ_iff]; rintro ⟨w, b⟩; dsimp only
    have hν : (1 - α : ℝ) ∈ Ioc (0 : ℝ) 1 := by rw [hα_eq]; norm_num
    have hv1 : vapnikErrorReal P 1 (linearResidual X Y wStar bStar) + 1 * (1 - α) = 2 / 3 := by
      rw [hvap_eval]; simp only [hz_star]; rw [hα_eq]; norm_num
    have hl := (isLeast_vapnikErrorReal_add_mul (P := P)
      (Z := linearResidual X Y wStar bStar) Integrable.of_finite hν).2 ⟨1, rfl⟩
    obtain ⟨t, ht⟩ := (isLeast_vapnikErrorReal_add_mul (P := P)
      (Z := linearResidual X Y w b) Integrable.of_finite hν).1
    dsimp only at hl ht; rw [show 1 - (1 - α) = α by ring, hα_eq] at hl ht
    have hlb := hvap_lb t w b
    have hsq : 5 / 3 ≤ (1 / 3 : ℝ) * (8 - 3 * ⟪w, e₀⟫) + (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (⟪w, e₀⟫ - 2), hnorm_ge w]
    rw [stochNuSVRObj_apply, stochNuSVRObj_apply, hw_sq, hα_eq, hlam_eq] at *; linarith
  have heps_min : IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) := by
    rw [isMinOn_univ_iff]; rintro ⟨w, b⟩; dsimp only
    have hstar : stochEpsSVRObj P X Y ε lam wStar bStar = 4 / 3 := by
      rw [stochEpsSVRObj_apply, hvap_eval, hw_sq]
      simp only [hz_star]; rw [hε_eq, hlam_eq]; norm_num
    have hlb := hvap_lb ε w b
    have hsq : 4 / 3 ≤ (1 / 3 : ℝ) * (8 - 3 * ⟪w, e₀⟫ - 2 * ε) + (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
      rw [hε_eq]; nlinarith [sq_nonneg (⟪w, e₀⟫ - 2), hnorm_ge w]
    simp only [stochEpsSVRObj_apply, hlam_eq, hε_eq] at hstar hlb hsq ⊢; linarith
  have hq_mem {β t : ℝ} (s : Finset (Fin 3)) (hβ : β ∈ Ioo (0 : ℝ) 1)
      (hlt : ∀ i : Fin 3, Zbar wStar i < t ↔ i ∈ s) (hle : ∀ i : Fin 3, Zbar wStar i ≤ t ↔ i ∈ s)
      (hcard : (s.card : ℝ) / 3 = β) : t ∈ rvQuantileInterval P β (Zbar wStar) := by
    rw [rvQuantileInterval_def, mem_erealQuantileInterval_iff_measureReal hβ, cdf_eq_real]
    dsimp only [P]
    rw [← Finset.coe_univ,
      Finset.measureReal_map_uniformOn_finset_apply Finset.univ (Zbar wStar) measurableSet_Iio,
      Finset.measureReal_map_uniformOn_finset_apply Finset.univ (Zbar wStar) measurableSet_Iic]
    simp only [mem_Iio, mem_Iic]
    have hce : ∀ (p : Fin 3 → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ s) →
        (Finset.univ.filter p).card = s.card := fun p _ hp ↦
      congrArg Finset.card (Finset.ext fun i ↦ by simp [hp i])
    rw [hce _ hlt, hce _ hle, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hcard]
    exact ⟨le_rfl, le_rfl⟩
  have hq13 : (1 / 2 : ℝ) ∈ rvQuantileInterval P ((1 - α) / 2) (Zbar wStar) := hq_mem {0}
    (by rw [hα_eq]; norm_num) (fun i ↦ by fin_cases i <;> simp [hZbar_star] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [hZbar_star] <;> norm_num) (by rw [hα_eq]; norm_num)
  have hq23 : (3 / 2 : ℝ) ∈ rvQuantileInterval P ((1 + α) / 2) (Zbar wStar) := hq_mem {0, 1}
    (by rw [hα_eq]; norm_num) (fun i ↦ by fin_cases i <;> simp [hZbar_star] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [hZbar_star] <;> norm_num) (by rw [hα_eq]; norm_num)
  have hα_Ico : α ∈ Ico (0 : ℝ) 1 := ⟨by rw [hα_eq]; norm_num, by rw [hα_eq]; norm_num⟩
  have hε_nn : 0 ≤ ε := by rw [hε_eq]; norm_num
  have hlam_pos : 0 < lam := by rw [hlam_eq]; norm_num
  have hspanY : ((2 * ε : ℝ) : EReal) <
      essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P :=
    hess_span Y 0 2 0 8 rfl rfl (by rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, hε_eq]; norm_num)
  have hnu_d := ((nuSVR_decomposition hX hY hα_Ico hlam_pos.le).1 wStar bStar).mp hnu_min
  have hcor := epsSVR_decomposition_of_lt_essSup_sub_essInf hX hY hε_nn hlam_pos hspanY
    (wStar := wStar) (bStar := bStar)
  have heps_c := hcor.1.mp heps_min
  have heps_d : IsMinOn (fun w : EuclideanSpace ℝ (Fin 1) ↦
        (vapnikDeviation P ε (ZbarLp w)).toReal + (lam / 2) * ‖w‖ ^ 2) univ wStar ∧
      bStar ∈ vapnikStatistic P ε (ZbarLp wStar) :=
    ⟨heps_c.1, (hcor.2 heps_c.1).2 ▸ heps_c.2⟩
  exact ⟨hw_ne, hα_Ico, hε_nn, hlam_pos, hspanY,
    hess_span (Zbar wStar) 0 2 0 2 (by simp [hZbar_star]) (by simp [hZbar_star])
      (by rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, hε_eq]; norm_num),
    hnu_min, hnu_d.1, hnu_d.2, heps_min, heps_d.1, heps_d.2,
    mem_vapnikAlphaSet_iff.mpr ⟨⟨by rw [hα_eq]; norm_num, by rw [hα_eq]; norm_num⟩,
      3 / 2, hq23, 1 / 2, hq13, by rw [hε_eq]; norm_num⟩,
    mem_vapnikShiftedQuantileStatistic_iff.mpr
      ⟨by simpa only [bStar, hε_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hq13,
       by simpa only [bStar, hε_eq, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using hq23⟩⟩

end Witness

end Papers.arxiv_2212_09178
