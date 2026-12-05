module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.Stieltjes
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Right-Continuous Bounded-Variation Functions and Hahn–Jordan Decompositions

Foundational real-analytic and signed-measure interfaces for `arXiv:2204.13667v1` (Sections 1–3):
the class $\mathbf{V}$ of right-continuous functions of bounded variation on `ℝ` vanishing at `-∞`,
degenerate step distribution functions $\mathds{1}_a$, signed Lebesgue–Stieltjes Borel measures,
total and prefix variation functionals, monotone $\mathbf{V}$ decompositions, and Hahn–Jordan
cumulative components.

## Main declarations

* `Papers.arxiv_2204_13667.IsRightContBVZeroAtBot`: membership in $\mathbf{V}$.
* `Papers.arxiv_2204_13667.stepCdf`: right-continuous Heaviside step CDF $\mathds{1}_a$.
* `Papers.arxiv_2204_13667.limAtTop`, `Papers.arxiv_2204_13667.signedStieltjesMeasure`,
  `Papers.arxiv_2204_13667.totalVariationReal`, `Papers.arxiv_2204_13667.prefixVariationReal`.
* `Papers.arxiv_2204_13667.IsMonotoneBVDecomp`, `Papers.arxiv_2204_13667.hahnJordanPos`,
  `Papers.arxiv_2204_13667.hahnJordanNeg`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 2 (`\label{ineq_fbv_var}`, `main.tex` lines 142–149, 257–260):
  `IsRightContBVZeroAtBot`, `signedStieltjesMeasure`, `totalVariationReal`, `prefixVariationReal`,
  `IsRightContBVZeroAtBot.abs_apply_le_prefixVariationReal`,
  `IsRightContBVZeroAtBot.prefixVariationReal_le_totalVariationReal`,
  `IsRightContBVZeroAtBot.tendsto_prefixVariationReal_atTop`, `IsMonotoneBVDecomp`.
* `arXiv:2204.13667v1`, Section 3 (`\label{eq_Gn_decom}`, `main.tex`
  lines 293–302): `hahnJordanPos`, `hahnJordanNeg`,
  `IsRightContBVZeroAtBot.eq_hahnJordanPos_sub_hahnJordanNeg`,
  `IsRightContBVZeroAtBot.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg`,
  `IsRightContBVZeroAtBot.isMonotoneBVDecomp_hahnJordan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Limit at `+∞` and class $\mathbf{V}$ of right-continuous BV functions vanishing at `-∞` -/

/-- The limit at `+∞` of `G : ℝ → ℝ`, defined as `limUnder Filter.atTop G`. -/
noncomputable def limAtTop (G : ℝ → ℝ) : ℝ := limUnder Filter.atTop G

theorem limAtTop_def (G : ℝ → ℝ) : limAtTop G = limUnder Filter.atTop G := (rfl)

/-- Every bounded-variation function `G : ℝ → ℝ` on `ℝ` converges at `+∞` to `limAtTop G`. -/
theorem tendsto_limAtTop_of_boundedVariationOn {G : ℝ → ℝ} (hG : BoundedVariationOn G Set.univ) :
    Filter.Tendsto G Filter.atTop (nhds (limAtTop G)) :=
  hG.tendsto_atTop_limUnder

section BVClass

variable {G G₁ G₂ F : ℝ → ℝ}

/-- Membership in $\mathbf{V}$: `G : ℝ → ℝ` has bounded variation on `ℝ`, is right-continuous
everywhere, and tends to `0` at `-∞`. -/
structure IsRightContBVZeroAtBot (G : ℝ → ℝ) : Prop where
  /-- Global bounded variation of `G` on `ℝ`. -/
  boundedVariationOn : BoundedVariationOn G Set.univ
  /-- Right-continuity of `G` at every real point. -/
  right_continuous : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x
  /-- Vanishing limit `lim_{x → -∞} G x = 0`. -/
  tendsto_atBot : Filter.Tendsto G Filter.atBot (nhds 0)

theorem isRightContBVZeroAtBot_def (G : ℝ → ℝ) :
    IsRightContBVZeroAtBot G ↔ BoundedVariationOn G Set.univ ∧
      (∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) ∧ Filter.Tendsto G Filter.atBot (nhds 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[simp, grind =]
theorem isRightContBVZeroAtBot_iff :
    IsRightContBVZeroAtBot G ↔ BoundedVariationOn G Set.univ ∧
      (∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) ∧ Filter.Tendsto G Filter.atBot (nhds 0) :=
  isRightContBVZeroAtBot_def G

/-- Every function in `IsRightContBVZeroAtBot` converges to `limAtTop G` at `+∞`. -/
theorem IsRightContBVZeroAtBot.tendsto_limAtTop (hG : IsRightContBVZeroAtBot G) :
    Filter.Tendsto G Filter.atTop (nhds (limAtTop G)) :=
  tendsto_limAtTop_of_boundedVariationOn hG.1

/-- The zero function belongs to `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.zero : IsRightContBVZeroAtBot (0 : ℝ → ℝ) :=
  ⟨by simp [BoundedVariationOn, eVariationOn.constant_on (s := Set.univ) (f := (0 : ℝ → ℝ))
      (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)],
    fun _ ↦ continuousWithinAt_const, tendsto_const_nhds⟩

/-- Closure of `IsRightContBVZeroAtBot` under pointwise addition. -/
theorem IsRightContBVZeroAtBot.add (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) : IsRightContBVZeroAtBot (G₁ + G₂) :=
  ⟨h₁.1.add h₂.1, fun x ↦ (h₁.2 x).add (h₂.2 x), by
    change Tendsto (fun x ↦ G₁ x + G₂ x) atBot (nhds 0); simpa using h₁.3.add h₂.3⟩

/-- Closure of `IsRightContBVZeroAtBot` under pointwise negation. -/
theorem IsRightContBVZeroAtBot.neg (hG : IsRightContBVZeroAtBot G) : IsRightContBVZeroAtBot (-G) :=
  ⟨by simpa [BoundedVariationOn] using hG.1, fun x ↦ (hG.2 x).neg, by
    change Tendsto (fun x ↦ -G x) atBot (nhds 0); simpa using hG.3.neg⟩

/-- Closure of `IsRightContBVZeroAtBot` under pointwise subtraction. -/
theorem IsRightContBVZeroAtBot.sub (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) : IsRightContBVZeroAtBot (G₁ - G₂) :=
  ⟨h₁.1.sub h₂.1, fun x ↦ (h₁.2 x).sub (h₂.2 x), by
    change Tendsto (fun x ↦ G₁ x - G₂ x) atBot (nhds 0); simpa using h₁.3.sub h₂.3⟩

/-- Closure of `IsRightContBVZeroAtBot` under scalar multiplication by `c : ℝ`. -/
theorem IsRightContBVZeroAtBot.const_mul (hG : IsRightContBVZeroAtBot G) (c : ℝ) :
    IsRightContBVZeroAtBot (fun x ↦ c * G x) :=
  ⟨(ContinuousLinearMap.lsmul ℝ ℝ c).lipschitzWith.comp_boundedVariationOn hG.1,
    fun x ↦ (hG.2 x).const_smul c, by simpa using hG.3.const_mul c⟩

/-- Every cumulative distribution function belongs to `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_of_isCdf (hF : IsCdf F) : IsRightContBVZeroAtBot F :=
  ⟨(hF.monotone.monotoneOn Set.univ).boundedVariationOn fun x _ ↦ by
      rw [abs_of_nonneg (hF.nonneg x)]; exact hF.le_one x,
    hF.continuousWithinAt_Ici, hF.tendsto_atBot⟩

/-- Right-continuity identifies `Function.rightLim G x` with `G x` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.rightLim_eq (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    Function.rightLim G x = G x := (hG.right_continuous x).rightLim_eq

/-- Vanishing at `-∞` gives `limUnder Filter.atBot G = 0` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.limUnder_atBot_eq_zero (hG : IsRightContBVZeroAtBot G) :
    limUnder Filter.atBot G = 0 := hG.tendsto_atBot.limUnder_eq

/-- Two functions in `IsRightContBVZeroAtBot` agreeing on a dense subset of `ℝ` are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_eqOn_dense (hG₁ : IsRightContBVZeroAtBot G₁)
    (hG₂ : IsRightContBVZeroAtBot G₂) {S : Set ℝ} (hS : Dense S) (heq : Set.EqOn G₁ G₂ S) :
    G₁ = G₂ := by
  funext x
  have hne : (nhdsWithin x (S ∩ Set.Ioi x)).NeBot := nhdsWithin_neBot.mpr fun U hU ↦ by
    obtain ⟨a, b, ⟨hax, hxb⟩, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨y, hyI, hyS⟩ :=
      hS.inter_open_nonempty (Set.Ioo x b) isOpen_Ioo ⟨(x + b) / 2, by linarith, by linarith⟩
    exact ⟨y, habU ⟨hax.trans hyI.1, hyI.2⟩, hyS, hyI.1⟩
  have hsub : S ∩ Set.Ioi x ⊆ Set.Ici x := Set.inter_subset_right.trans Set.Ioi_subset_Ici_self
  exact tendsto_nhds_unique (((hG₁.2 x).mono hsub).congr'
    (eventually_nhdsWithin_of_forall (s := S ∩ Set.Ioi x) fun _ hy ↦ heq hy.1))
    ((hG₂.2 x).mono hsub)

/-- Two functions in `IsRightContBVZeroAtBot` agreeing outside a countable set are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_countable_compl (hG₁ : IsRightContBVZeroAtBot G₁)
    (hG₂ : IsRightContBVZeroAtBot G₂) {D : Set ℝ} (hD : D.Countable) (heq : ∀ x ∉ D, G₁ x = G₂ x) :
    G₁ = G₂ :=
  hG₁.eq_of_eqOn_dense hG₂ (Set.Countable.dense_compl ℝ hD) fun x hx ↦ heq x hx

end BVClass

/-! ### Degenerate step distribution function $\mathds{1}_a$ -/

/-- The degenerate step distribution function $\mathds{1}_a(x)$, equal to `1` for `a ≤ x` and `0`
for `x < a`, coinciding with `(cdf (Measure.dirac a) : ℝ → ℝ)`. -/
noncomputable def stepCdf (a x : ℝ) : ℝ := cdf (Measure.dirac a) x

theorem stepCdf_def (a : ℝ) : stepCdf a = fun x ↦ cdf (Measure.dirac a) x := (rfl)

theorem stepCdf_apply_eq_ite (a x : ℝ) : stepCdf a x = if a ≤ x then 1 else 0 := by
  rw [stepCdf, cdf_eq_real, Measure.real, Measure.dirac_apply' a measurableSet_Iic]
  by_cases h : a ≤ x <;> simp [h]

@[simp, grind =]
theorem stepCdf_of_le {a x : ℝ} (h : a ≤ x) : stepCdf a x = 1 := by
  simp [stepCdf_apply_eq_ite, h]

@[simp, grind =]
theorem stepCdf_of_lt {a x : ℝ} (h : x < a) : stepCdf a x = 0 := by
  simp [stepCdf_apply_eq_ite, not_le.mpr h]

/-- For every `a : ℝ`, `stepCdf a` is a cumulative distribution function. -/
theorem isCdf_stepCdf (a : ℝ) : IsCdf (stepCdf a) := isCdf_cdf (Measure.dirac a)

/-- For every `a : ℝ`, `stepCdf a` belongs to `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_stepCdf (a : ℝ) : IsRightContBVZeroAtBot (stepCdf a) :=
  isRightContBVZeroAtBot_of_isCdf (isCdf_stepCdf a)

/-! ### Signed Lebesgue–Stieltjes measure, `+∞` limit, and variation functionals -/

section SignedMeasureAndVariation

variable {G G₁ G₂ F : ℝ → ℝ}

/-- Every cumulative distribution function has `limAtTop F = 1`. -/
theorem limAtTop_of_isCdf (hF : IsCdf F) : limAtTop F = 1 := hF.tendsto_atTop.limUnder_eq

@[simp, grind =]
theorem limAtTop_zero : limAtTop (0 : ℝ → ℝ) = 0 :=
  (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

@[simp, grind =]
theorem limAtTop_stepCdf (a : ℝ) : limAtTop (stepCdf a) = 1 :=
  limAtTop_of_isCdf (isCdf_stepCdf a)

/-- Additivity of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_add (h₁ : BoundedVariationOn G₁ Set.univ) (h₂ : BoundedVariationOn G₂ Set.univ) :
    limAtTop (G₁ + G₂) = limAtTop G₁ + limAtTop G₂ :=
  ((tendsto_limAtTop_of_boundedVariationOn h₁).add
    (tendsto_limAtTop_of_boundedVariationOn h₂)).limUnder_eq

/-- Subtractivity of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_sub (h₁ : BoundedVariationOn G₁ Set.univ) (h₂ : BoundedVariationOn G₂ Set.univ) :
    limAtTop (G₁ - G₂) = limAtTop G₁ - limAtTop G₂ :=
  ((tendsto_limAtTop_of_boundedVariationOn h₁).sub
    (tendsto_limAtTop_of_boundedVariationOn h₂)).limUnder_eq

/-- Scalar homogeneity of `limAtTop` on bounded-variation functions. -/
theorem limAtTop_const_mul (hG : BoundedVariationOn G Set.univ) (c : ℝ) :
    limAtTop (fun x ↦ c * G x) = c * limAtTop G :=
  ((tendsto_limAtTop_of_boundedVariationOn hG).const_mul c).limUnder_eq

/-- Signed Lebesgue–Stieltjes Borel measure generated by `G : ℝ → ℝ`. -/
noncomputable def signedStieltjesMeasure (G : ℝ → ℝ) : MeasureTheory.SignedMeasure ℝ := by
  classical exact if h : BoundedVariationOn G Set.univ then h.vectorMeasure else 0

theorem signedStieltjesMeasure_def (G : ℝ → ℝ) :
    signedStieltjesMeasure G = @dite _ (BoundedVariationOn G Set.univ) (Classical.propDecidable _)
      (fun h ↦ h.vectorMeasure) (fun _ ↦ 0) := (rfl)

@[simp, grind =]
theorem signedStieltjesMeasure_of_boundedVariationOn (h : BoundedVariationOn G Set.univ) :
    signedStieltjesMeasure G = h.vectorMeasure := by
  rw [signedStieltjesMeasure_def, dite_eq_left h]

/-- Real total variation `‖G‖ = (eVariationOn G Set.univ).toReal` on `ℝ`. -/
noncomputable def totalVariationReal (G : ℝ → ℝ) : ℝ := (eVariationOn G Set.univ).toReal

theorem totalVariationReal_def (G : ℝ → ℝ) :
    totalVariationReal G = (eVariationOn G Set.univ).toReal := (rfl)

/-- Real prefix variation `|G|(x) = (eVariationOn G (Set.Iic x)).toReal` on `(-∞, x]`. -/
noncomputable def prefixVariationReal (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (eVariationOn G (Set.Iic x)).toReal

theorem prefixVariationReal_def (G : ℝ → ℝ) :
    prefixVariationReal G = fun x ↦ (eVariationOn G (Set.Iic x)).toReal := (rfl)

theorem prefixVariationReal_apply (G : ℝ → ℝ) (x : ℝ) :
    prefixVariationReal G x = (eVariationOn G (Set.Iic x)).toReal := (rfl)

/-- Evaluation of `signedStieltjesMeasure G` on `(a, b]` (`a ≤ b`) on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_Ioc (hG : IsRightContBVZeroAtBot G) {a b : ℝ} (hab : a ≤ b) :
    signedStieltjesMeasure G (Set.Ioc a b) = G b - G a := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.1, hG.1.vectorMeasure_Ioc hab,
    hG.rightLim_eq, hG.rightLim_eq]

/-- Evaluation of `signedStieltjesMeasure G` on `(-∞, x]` for `G` in `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_Iic (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    signedStieltjesMeasure G (Set.Iic x) = G x := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.1, hG.1.vectorMeasure_Iic, hG.rightLim_eq,
    hG.limUnder_atBot_eq_zero, sub_zero]

/-- Evaluation of `signedStieltjesMeasure G` on `Set.univ` for `G` in `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_univ (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure G Set.univ = limAtTop G := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.1, hG.1.vectorMeasure_univ,
    hG.limUnder_atBot_eq_zero, sub_zero, limAtTop_def]

private lemma signedMeasure_ext_of_Iic {μ ν : SignedMeasure ℝ}
    (h : ∀ x : ℝ, μ (Set.Iic x) = ν (Set.Iic x)) : μ = ν := by
  have hadd (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (s : Set ℝ) :
      ((μ₁ + μ₂) s).toReal = μ₁.real s + μ₂.real s := by
    simp [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def]
  have heq : μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart =
      ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
    Measure.ext_of_Iic _ _ fun x ↦ (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp <| by
        have hx := h x; rw [μ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
          ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic] at hx
        rw [hadd, hadd]; linarith
  ext s hs; rw [μ.apply_eq_posPart_real_sub_negPart_real hs,
    ν.apply_eq_posPart_real_sub_negPart_real hs]
  have hs' := congr_arg (fun ρ : Measure ℝ ↦ (ρ s).toReal) heq; simp only [hadd] at hs'; linarith

/-- Two functions in `IsRightContBVZeroAtBot` with the same `signedStieltjesMeasure` are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_signedStieltjesMeasure_eq (hG₁ : IsRightContBVZeroAtBot G₁)
    (hG₂ : IsRightContBVZeroAtBot G₂) (h : signedStieltjesMeasure G₁ = signedStieltjesMeasure G₂) :
    G₁ = G₂ := by
  funext x
  rw [← signedStieltjesMeasure_Iic hG₁ x, ← signedStieltjesMeasure_Iic hG₂ x, h]

local instance instIsProbabilityMeasureCdfToStieltjes {F : ℝ → ℝ} (hF : IsCdf F) :
    IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure

/-- For `hF : IsCdf F`, `signedStieltjesMeasure F` equals `hF.toStieltjesFunction.measure`. -/
theorem signedStieltjesMeasure_of_isCdf (hF : IsCdf F) :
    signedStieltjesMeasure F = hF.toStieltjesFunction.measure.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic (isRightContBVZeroAtBot_of_isCdf hF) x,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic, ← cdf_eq_real, hF.cdf_measure]

@[simp, grind =]
theorem signedStieltjesMeasure_stepCdf (a : ℝ) :
    signedStieltjesMeasure (stepCdf a) = (Measure.dirac a).toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic (isRightContBVZeroAtBot_stepCdf a) x,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic, ← cdf_eq_real, stepCdf]

@[simp, grind =]
theorem signedStieltjesMeasure_zero : signedStieltjesMeasure (0 : ℝ → ℝ) = 0 :=
  signedMeasure_ext_of_Iic fun x ↦ by rw [signedStieltjesMeasure_Iic .zero x]; simp

/-- Additivity of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_add (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) :
    signedStieltjesMeasure (G₁ + G₂) = signedStieltjesMeasure G₁ + signedStieltjesMeasure G₂ :=
  signedMeasure_ext_of_Iic fun x ↦ by simp [signedStieltjesMeasure_Iic (h₁.add h₂),
    signedStieltjesMeasure_Iic h₁, signedStieltjesMeasure_Iic h₂]

/-- Subtractivity of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_sub (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) :
    signedStieltjesMeasure (G₁ - G₂) = signedStieltjesMeasure G₁ - signedStieltjesMeasure G₂ :=
  signedMeasure_ext_of_Iic fun x ↦ by simp [signedStieltjesMeasure_Iic (h₁.sub h₂),
    signedStieltjesMeasure_Iic h₁, signedStieltjesMeasure_Iic h₂]

/-- Negation equivariance of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_neg (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure (-G) = -signedStieltjesMeasure G :=
  signedMeasure_ext_of_Iic fun x ↦ by
    simp [signedStieltjesMeasure_Iic hG.neg, signedStieltjesMeasure_Iic hG]

/-- Scalar homogeneity of `signedStieltjesMeasure` on `IsRightContBVZeroAtBot`. -/
theorem signedStieltjesMeasure_const_mul (hG : IsRightContBVZeroAtBot G) (c : ℝ) :
    signedStieltjesMeasure (fun x ↦ c * G x) = c • signedStieltjesMeasure G :=
  signedMeasure_ext_of_Iic fun x ↦ by
    simp [signedStieltjesMeasure_Iic (hG.const_mul c), signedStieltjesMeasure_Iic hG]

/-- Variation of `signedStieltjesMeasure G` on `(-∞, x]` equals `eVariationOn G (Set.Iic x)`. -/
theorem variation_signedStieltjesMeasure_Iic (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    (signedStieltjesMeasure G).variation (Set.Iic x) = eVariationOn G (Set.Iic x) := by
  rw [signedStieltjesMeasure_of_boundedVariationOn hG.1]
  refine le_antisymm ?_ (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
  · refine hG.1.variation_vectorMeasure_Iic_le.trans_eq ?_
    rw [hG.rightLim_eq x, ← eDist_eq_eNorm_sub, hG.1.eVariationOn_Iic_eq_Iio_add_edist]
  · refine (eVariationOn.sum_le (s := Set.Ioc (u 0 - 1) x) hu fun i ↦
      ⟨by linarith [hu (Nat.zero_le i)], hus i⟩).trans ?_
    conv_lhs => rw [← funext hG.rightLim_eq, ← hG.1.variation_vectorMeasure_Ioc]
    exact measure_mono Set.Ioc_subset_Iic_self

/-- Variation of `signedStieltjesMeasure G` on `Set.univ` equals `eVariationOn G Set.univ`. -/
theorem variation_signedStieltjesMeasure_univ (hG : IsRightContBVZeroAtBot G) :
    (signedStieltjesMeasure G).variation Set.univ = eVariationOn G Set.univ := by
  refine le_antisymm (by rw [signedStieltjesMeasure_of_boundedVariationOn hG.1]; exact
    hG.1.variation_vectorMeasure_univ_le) (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
  exact (eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun _ hi ↦ hu hi).trans
    ((variation_signedStieltjesMeasure_Iic hG (u n)).symm.le.trans
      (measure_mono (Set.subset_univ _)))

/-- Real prefix variation bridge for `(signedStieltjesMeasure G).variation`. -/
theorem variationReal_signedStieltjesMeasure_Iic (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    (signedStieltjesMeasure G).variation.real (Set.Iic x) = prefixVariationReal G x := by
  rw [measureReal_def, variation_signedStieltjesMeasure_Iic hG x, prefixVariationReal_apply]

/-- Real total variation bridge for `(signedStieltjesMeasure G).variation`. -/
theorem variationReal_signedStieltjesMeasure_univ (hG : IsRightContBVZeroAtBot G) :
    (signedStieltjesMeasure G).variation.real Set.univ = totalVariationReal G := by
  rw [measureReal_def, variation_signedStieltjesMeasure_univ hG, totalVariationReal_def]

/-- Total variation `totalVariationReal G` is nonnegative. -/
theorem totalVariationReal_nonneg (G : ℝ → ℝ) : 0 ≤ totalVariationReal G := ENNReal.toReal_nonneg

@[simp, grind =]
theorem totalVariationReal_zero : totalVariationReal (0 : ℝ → ℝ) = 0 := by
  rw [← variationReal_signedStieltjesMeasure_univ .zero, signedStieltjesMeasure_zero]; simp

/-- Prefix variation `prefixVariationReal G x` is nonnegative. -/
theorem prefixVariationReal_nonneg (G : ℝ → ℝ) (x : ℝ) : 0 ≤ prefixVariationReal G x :=
  ENNReal.toReal_nonneg

/-- Subadditivity of `totalVariationReal` for sums of bounded-variation functions. -/
theorem totalVariationReal_add_le (h₁ : BoundedVariationOn G₁ Set.univ)
    (h₂ : BoundedVariationOn G₂ Set.univ) :
    totalVariationReal (G₁ + G₂) ≤ totalVariationReal G₁ + totalVariationReal G₂ := by
  rw [totalVariationReal_def, totalVariationReal_def, totalVariationReal_def,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) eVariationOn.add_le

/-- Subadditivity of `totalVariationReal` for differences of bounded-variation functions. -/
theorem totalVariationReal_sub_le (h₁ : BoundedVariationOn G₁ Set.univ)
    (h₂ : BoundedVariationOn G₂ Set.univ) :
    totalVariationReal (G₁ - G₂) ≤ totalVariationReal G₁ + totalVariationReal G₂ := by
  rw [totalVariationReal_def, totalVariationReal_def, totalVariationReal_def,
    ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) eVariationOn.sub_le

/-- Monotonicity of `prefixVariationReal G` for `G` in `IsRightContBVZeroAtBot`. -/
theorem prefixVariationReal_mono (hG : IsRightContBVZeroAtBot G) :
    Monotone (prefixVariationReal G) := fun _ _ hxy ↦ ENNReal.toReal_mono
  (hG.1.mono (Set.subset_univ _)) (eVariationOn.mono G (Set.Iic_subset_Iic.mpr hxy))

/-- Pointwise bound `|G x| ≤ prefixVariationReal G x` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.abs_apply_le_prefixVariationReal (hG : IsRightContBVZeroAtBot G)
    (x : ℝ) : |G x| ≤ prefixVariationReal G x := by
  rw [← signedStieltjesMeasure_Iic hG x, ← Real.norm_eq_abs,
    ← variationReal_signedStieltjesMeasure_Iic hG x, ← SignedMeasure.totalVariation_eq_variation]
  exact SignedMeasure.norm_le_totalVariation (signedStieltjesMeasure G) (Set.Iic x)

/-- Bound `prefixVariationReal G x ≤ totalVariationReal G` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.prefixVariationReal_le_totalVariationReal
    (hG : IsRightContBVZeroAtBot G) (x : ℝ) : prefixVariationReal G x ≤ totalVariationReal G :=
  ENNReal.toReal_mono hG.1 (eVariationOn.mono G (Set.subset_univ _))

/-- Uniform bound `|G x| ≤ totalVariationReal G` on `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.abs_apply_le_totalVariationReal (hG : IsRightContBVZeroAtBot G)
    (x : ℝ) : |G x| ≤ totalVariationReal G :=
  (hG.abs_apply_le_prefixVariationReal x).trans (hG.prefixVariationReal_le_totalVariationReal x)

/-- Limit `lim_{x → +∞} |G|(x) = ‖G‖` for `G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.tendsto_prefixVariationReal_atTop (hG : IsRightContBVZeroAtBot G) :
    Filter.Tendsto (prefixVariationReal G) Filter.atTop (nhds (totalVariationReal G)) := by
  rw [show prefixVariationReal G = fun x ↦ (signedStieltjesMeasure G).variation.real (Set.Iic x)
    from funext fun x ↦ (variationReal_signedStieltjesMeasure_Iic hG x).symm,
    ← variationReal_signedStieltjesMeasure_univ hG]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_Iic_atTop (signedStieltjesMeasure G).variation)

/-- Membership of `prefixVariationReal G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.bv_prefixVariationReal (hG : IsRightContBVZeroAtBot G) :
    IsRightContBVZeroAtBot (prefixVariationReal G) := by
  let μ := (signedStieltjesMeasure G).variation
  rw [show prefixVariationReal G = fun x ↦ μ.real (Set.Iic x)
    from funext fun x ↦ (variationReal_signedStieltjesMeasure_Iic hG x).symm]
  by_cases hμ : μ Set.univ = 0
  · have h₀ : (fun x ↦ μ.real (Set.Iic x)) = 0 :=
      funext fun _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ]
    exact h₀ ▸ .zero
  · let ρ : Measure ℝ := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩
    have hne : (μ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ _⟩
    have heq : (fun x ↦ μ.real (Set.Iic x)) = fun x ↦ μ.real Set.univ * cdf ρ x := funext fun x ↦ by
      simp [ρ, cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hne]
    exact heq ▸ (isRightContBVZeroAtBot_of_isCdf (isCdf_cdf ρ)).const_mul (μ.real Set.univ)

/-- Every monotone function in `IsRightContBVZeroAtBot` is nonnegative everywhere. -/
theorem nonneg_of_monotone (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) (x : ℝ) :
    0 ≤ G x := le_of_tendsto hG.3 (eventually_atBot.mpr ⟨x, fun _ hy ↦ hmono hy⟩)

/-- Every monotone function in `IsRightContBVZeroAtBot` has nonnegative `limAtTop`. -/
theorem limAtTop_nonneg_of_monotone (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    0 ≤ limAtTop G :=
  ge_of_tendsto' hG.tendsto_limAtTop fun x ↦ nonneg_of_monotone hG hmono x

/-- Bundled `StieltjesFunction ℝ` of a monotone function `G` in `IsRightContBVZeroAtBot`. -/
def IsRightContBVZeroAtBot.toStieltjesFunction (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) : StieltjesFunction ℝ := ⟨G, hmono, hG.right_continuous⟩

@[simp, grind =]
theorem IsRightContBVZeroAtBot.coe_toStieltjesFunction
    (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    ((hG.toStieltjesFunction hmono : StieltjesFunction ℝ) : ℝ → ℝ) = G := (rfl)

/-- Finiteness of `(hG.toStieltjesFunction hmono).measure`. -/
instance IsRightContBVZeroAtBot.instIsFiniteMeasureToStieltjesFunction
    (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
  (hG.toStieltjesFunction hmono).isFiniteMeasure hG.3 hG.tendsto_limAtTop

/-- Monotone functions in `IsRightContBVZeroAtBot` generate positive Stieltjes measures. -/
theorem signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) :
    signedStieltjesMeasure G = (hG.toStieltjesFunction hmono).measure.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic hG x, Measure.toSignedMeasure_apply_measurable measurableSet_Iic,
      measureReal_def, (hG.toStieltjesFunction hmono).measure_Iic hG.3 x,
      IsRightContBVZeroAtBot.coe_toStieltjesFunction, sub_zero,
      ENNReal.toReal_ofReal (nonneg_of_monotone hG hmono x)]

/-- For monotone `G` in `IsRightContBVZeroAtBot`, `prefixVariationReal G x = G x`. -/
theorem prefixVariationReal_eq_of_monotone (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G)
    (x : ℝ) : prefixVariationReal G x = G x := by
  have h := signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone hG hmono
  rw [← variationReal_signedStieltjesMeasure_Iic hG x, h, Measure.variation_toSignedMeasure,
    ← Measure.toSignedMeasure_apply_measurable measurableSet_Iic, ← h,
    signedStieltjesMeasure_Iic hG x]

/-- For monotone `G` in `IsRightContBVZeroAtBot`, `totalVariationReal G = limAtTop G`. -/
theorem totalVariationReal_eq_limAtTop_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) : totalVariationReal G = limAtTop G := by
  have h := signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone hG hmono
  rw [← variationReal_signedStieltjesMeasure_univ hG, h, Measure.variation_toSignedMeasure,
    ← Measure.toSignedMeasure_apply_measurable .univ, ← h, signedStieltjesMeasure_univ hG]

@[simp, grind =]
theorem totalVariationReal_stepCdf (a : ℝ) : totalVariationReal (stepCdf a) = 1 := by
  rw [totalVariationReal_eq_limAtTop_of_monotone (isRightContBVZeroAtBot_stepCdf a)
    (isCdf_stepCdf a).monotone, limAtTop_stepCdf]

end SignedMeasureAndVariation

/-! ### Monotone decompositions and Hahn–Jordan decomposition in $\mathbf{V}$ -/

section HahnJordan

variable {G G_pos G_neg : ℝ → ℝ}

/-- A decomposition `G = G_pos - G_neg` with `G_pos, G_neg ∈ V` both monotone. -/
structure IsMonotoneBVDecomp (G G_pos G_neg : ℝ → ℝ) : Prop where
  /-- Membership of the positive part in `IsRightContBVZeroAtBot`. -/
  bv_pos : IsRightContBVZeroAtBot G_pos
  /-- Monotonicity of the positive part. -/
  monotone_pos : Monotone G_pos
  /-- Membership of the negative part in `IsRightContBVZeroAtBot`. -/
  bv_neg : IsRightContBVZeroAtBot G_neg
  /-- Monotonicity of the negative part. -/
  monotone_neg : Monotone G_neg
  /-- Pointwise identity `G x = G_pos x - G_neg x`. -/
  eq_sub : ∀ x : ℝ, G x = G_pos x - G_neg x

theorem isMonotoneBVDecomp_def (G G_pos G_neg : ℝ → ℝ) :
    IsMonotoneBVDecomp G G_pos G_neg ↔
      IsRightContBVZeroAtBot G_pos ∧ Monotone G_pos ∧ IsRightContBVZeroAtBot G_neg ∧
        Monotone G_neg ∧ ∀ x : ℝ, G x = G_pos x - G_neg x :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

@[simp, grind =]
theorem isMonotoneBVDecomp_iff :
    IsMonotoneBVDecomp G G_pos G_neg ↔
      IsRightContBVZeroAtBot G_pos ∧ Monotone G_pos ∧ IsRightContBVZeroAtBot G_neg ∧
        Monotone G_neg ∧ ∀ x : ℝ, G x = G_pos x - G_neg x :=
  isMonotoneBVDecomp_def G G_pos G_neg

/-- Any `G` admitting a monotone `V`-decomposition belongs to `IsRightContBVZeroAtBot` and
satisfies `totalVariationReal G ≤ limAtTop G + 2 * limAtTop G_neg`. -/
theorem IsMonotoneBVDecomp.totalVariationReal_le (h : IsMonotoneBVDecomp G G_pos G_neg) :
    totalVariationReal G ≤ limAtTop G + 2 * limAtTop G_neg := by
  have hG_eq : G = G_pos - G_neg := funext h.eq_sub
  have hlim : limAtTop G = limAtTop G_pos - limAtTop G_neg := by
    rw [hG_eq, limAtTop_sub h.bv_pos.1 h.bv_neg.1]
  have htv : totalVariationReal G ≤ totalVariationReal G_pos + totalVariationReal G_neg := by
    rw [hG_eq]; exact totalVariationReal_sub_le h.bv_pos.1 h.bv_neg.1
  rw [totalVariationReal_eq_limAtTop_of_monotone h.bv_pos h.monotone_pos,
    totalVariationReal_eq_limAtTop_of_monotone h.bv_neg h.monotone_neg] at htv
  linarith

/-- Positive Hahn–Jordan cumulative component `G⁺(x) = μ_G⁺((-∞, x])`. -/
noncomputable def hahnJordanPos (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (signedStieltjesMeasure G).toJordanDecomposition.posPart.real (Set.Iic x)

theorem hahnJordanPos_def (G : ℝ → ℝ) : hahnJordanPos G =
    fun x ↦ (signedStieltjesMeasure G).toJordanDecomposition.posPart.real (Set.Iic x) := (rfl)

theorem hahnJordanPos_apply (G : ℝ → ℝ) (x : ℝ) : hahnJordanPos G x =
    (signedStieltjesMeasure G).toJordanDecomposition.posPart.real (Set.Iic x) := (rfl)

/-- Negative Hahn–Jordan cumulative component `G⁻(x) = μ_G⁻((-∞, x])`. -/
noncomputable def hahnJordanNeg (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  (signedStieltjesMeasure G).toJordanDecomposition.negPart.real (Set.Iic x)

theorem hahnJordanNeg_def (G : ℝ → ℝ) : hahnJordanNeg G =
    fun x ↦ (signedStieltjesMeasure G).toJordanDecomposition.negPart.real (Set.Iic x) := (rfl)

theorem hahnJordanNeg_apply (G : ℝ → ℝ) (x : ℝ) : hahnJordanNeg G x =
    (signedStieltjesMeasure G).toJordanDecomposition.negPart.real (Set.Iic x) := (rfl)

/-- Monotonicity of `hahnJordanPos G`. -/
theorem monotone_hahnJordanPos (G : ℝ → ℝ) : Monotone (hahnJordanPos G) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top _ _)

/-- Monotonicity of `hahnJordanNeg G`. -/
theorem monotone_hahnJordanNeg (G : ℝ → ℝ) : Monotone (hahnJordanNeg G) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top _ _)

/-- Hahn–Jordan decomposition `G x = hahnJordanPos G x - hahnJordanNeg G x`. -/
theorem IsRightContBVZeroAtBot.eq_hahnJordanPos_sub_hahnJordanNeg (hG : IsRightContBVZeroAtBot G)
    (x : ℝ) : G x = hahnJordanPos G x - hahnJordanNeg G x := by
  rw [← signedStieltjesMeasure_Iic hG x,
    (signedStieltjesMeasure G).apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
    hahnJordanPos_apply, hahnJordanNeg_apply]

/-- Hahn–Jordan prefix variation `prefixVariationReal G x = hahnJordanPos G x + hahnJordanNeg G x`.
-/
theorem IsRightContBVZeroAtBot.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg
    (hG : IsRightContBVZeroAtBot G) (x : ℝ) :
    prefixVariationReal G x = hahnJordanPos G x + hahnJordanNeg G x := by
  rw [← variationReal_signedStieltjesMeasure_Iic hG x, ← SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation, measureReal_add_apply, hahnJordanPos_apply, hahnJordanNeg_apply]

/-- Membership of `hahnJordanPos G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.bv_hahnJordanPos (hG : IsRightContBVZeroAtBot G) :
    IsRightContBVZeroAtBot (hahnJordanPos G) := by
  have heq : hahnJordanPos G = fun x ↦ (1 / 2 : ℝ) * ((prefixVariationReal G + G) x) :=
    funext fun x ↦ by
      simp only [Pi.add_apply]; linarith [hG.eq_hahnJordanPos_sub_hahnJordanNeg x,
        hG.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg x]
  exact heq ▸ (hG.bv_prefixVariationReal.add hG).const_mul (1 / 2)

/-- Membership of `hahnJordanNeg G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.bv_hahnJordanNeg (hG : IsRightContBVZeroAtBot G) :
    IsRightContBVZeroAtBot (hahnJordanNeg G) := by
  have heq : hahnJordanNeg G = fun x ↦ (1 / 2 : ℝ) * ((prefixVariationReal G - G) x) :=
    funext fun x ↦ by
      simp only [Pi.sub_apply]; linarith [hG.eq_hahnJordanPos_sub_hahnJordanNeg x,
        hG.prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg x]
  exact heq ▸ (hG.bv_prefixVariationReal.sub hG).const_mul (1 / 2)

/-- The Hahn–Jordan cumulative components `(hahnJordanPos G, hahnJordanNeg G)` form a monotone
`V`-decomposition of every `G` in `IsRightContBVZeroAtBot`. -/
theorem IsRightContBVZeroAtBot.isMonotoneBVDecomp_hahnJordan (hG : IsRightContBVZeroAtBot G) :
    IsMonotoneBVDecomp G (hahnJordanPos G) (hahnJordanNeg G) :=
  ⟨hG.bv_hahnJordanPos, monotone_hahnJordanPos G, hG.bv_hahnJordanNeg, monotone_hahnJordanNeg G,
    hG.eq_hahnJordanPos_sub_hahnJordanNeg⟩

/-- Identification of `signedStieltjesMeasure (hahnJordanPos G)` with `posPart.toSignedMeasure`. -/
theorem IsRightContBVZeroAtBot.signedStieltjesMeasure_hahnJordanPos
    (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure (hahnJordanPos G) =
      (signedStieltjesMeasure G).toJordanDecomposition.posPart.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic hG.bv_hahnJordanPos x, hahnJordanPos_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic]

/-- Identification of `signedStieltjesMeasure (hahnJordanNeg G)` with `negPart.toSignedMeasure`. -/
theorem IsRightContBVZeroAtBot.signedStieltjesMeasure_hahnJordanNeg
    (hG : IsRightContBVZeroAtBot G) :
    signedStieltjesMeasure (hahnJordanNeg G) =
      (signedStieltjesMeasure G).toJordanDecomposition.negPart.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [signedStieltjesMeasure_Iic hG.bv_hahnJordanNeg x, hahnJordanNeg_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic]

/-- Total variation of `hahnJordanNeg G` equals `limAtTop (hahnJordanNeg G)`. -/
theorem IsRightContBVZeroAtBot.totalVariationReal_hahnJordanNeg (hG : IsRightContBVZeroAtBot G) :
    totalVariationReal (hahnJordanNeg G) = limAtTop (hahnJordanNeg G) :=
  totalVariationReal_eq_limAtTop_of_monotone hG.bv_hahnJordanNeg (monotone_hahnJordanNeg G)

end HahnJordan

end Papers.arxiv_2204_13667
