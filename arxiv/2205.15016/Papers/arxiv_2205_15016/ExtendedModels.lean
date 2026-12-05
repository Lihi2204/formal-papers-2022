module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.Foundations
public import Papers.arxiv_2205_15016.DiscretePFL
public import Papers.arxiv_2205_15016.DiscreteConditional
public import Papers.arxiv_2205_15016.Models
public import PaperLib.Order.Lattice.ParametricTriangularNorm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Models of the Probabilistic Fuzzy Logic Framework (Sections 8.4–8.8)

Formalization of Sections 8.4–8.8 (`\label{RFM}` through `\label{randomgeneralizedmodel}`,
lines 1037–1072) of Amir Saki and Usef Faghihi, *"A Fundamental Probabilistic Fuzzy Logic Framework
Suitable for Causal Reasoning"* (`arXiv:2205.15016v1`), continuing
`Papers.«arxiv-2205.15016».Models`:

## Main declarations

* **Relative Fuzzy Model (Section 8.4)**: `relNorm`, `relFuzzyProb`, `relFuzzyProbUnit`,
  `relFuzzyCondProb`, `relFuzzyCondProb_godel_eq_simpleFuzzyCondProb`,
  `counterexample_rfm_godel_ne_simple`.
* **Membership Degree Scaled Model (Section 8.5)**: `scaledFuzzyProb`, `scaledFuzzyProbUnit`,
  `stdScaledCondProb`, `nonStdScaledCondProb`, `nonStdScaledCondProb_bayes`.
* **Generalized Membership Degree Based Models (Section 8.6)**: `genPowerAttr`, `constPowerAttr`,
  `genPowerAttr_one`, `genPowerAttr_lt_of_one_lt`, `lt_genPowerAttr_of_lt_one`.
* **Generalized & Random Generalized Standard Models (Sections 8.7–8.8)**: `genStdCondProb`,
  `genStdCondProbClamped`, `genStdCondProb_eq_stdCondProb_one`, `genStdCondProb_mono_scale`,
  `genStdCondProbClamped_eq_genStdCondProb`, `integral_bernoulli_scale_factor`,
  `integral_randomGenStdCondProbClamped`, `integral_randomGenStdCondProb`, `bernoulli70Weight`,
  `bernoulli70Measure`, `bernoulli70RV`, `bernoulli70_integral_scale_factor`.

## Source correspondence

* Section 8.4 (`\label{RFM}`, lines 1037–1043): Relative Fuzzy Model (`relNorm`, `relFuzzyProb`,
  `relFuzzyCondProb`, `relFuzzyCondProb_godel_eq_simpleFuzzyCondProb`).
* Section 8.5 (lines 1044–1051): Membership Degree Scaled Model (`scaledFuzzyProb`,
  `stdScaledCondProb`, `nonStdScaledCondProb`, `nonStdScaledCondProb_bayes`).
* Section 8.6 (lines 1052–1060): Generalized Membership Degree Based Models (`genPowerAttr`,
  `constPowerAttr`, `genPowerAttr_lt_of_one_lt`, `lt_genPowerAttr_of_lt_one`).
* Sections 8.7–8.8 (`\label{generlizedmodel}`, `\label{randomgeneralizedmodel}`, lines 1061–1072):
  Generalized & Random Generalized Standard Models (`genStdCondProb`, `genStdCondProbClamped`,
  `integral_bernoulli_scale_factor`, `integral_randomGenStdCondProb`, `bernoulli70Measure`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma cond_real_inter_mul' {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t * P.real s = P.real (s ∩ t) := by
  have h := congrArg ENNReal.toReal (cond_mul_eq_inter hs t P)
  simpa only [ENNReal.toReal_mul, ← measureReal_def] using h

private lemma toMeasure_real_ofFintype' {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw₀ : ∀ a, 0 ≤ w a)
    (hw₁ : ∑ a : α, ENNReal.ofReal (w a) = 1) (A : Set α) :
    (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) hw₁).toMeasure.real A =
      ∑ a : α, A.indicator w a := by
  let p := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) hw₁
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hne : ∀ a ∈ Finset.univ, A.indicator (⇑p) a ≠ ⊤ := fun a _ ↦ by
    by_cases ha : a ∈ A <;> simp [ha, PMF.apply_ne_top]
  rw [measureReal_def, PMF.toMeasure_apply (p := p) hmeas, tsum_fintype, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> simp [p, ha, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀ a)]

end Helpers

/-! ### Section 8.4: Relative Fuzzy Model -/

section RelativeFuzzyModel

/-- Relative normalization $\|x\| = \mu_A(x) + \mu_B(x) + \mu_C(x)$ of three fuzzy attributes. -/
def relNorm (A B C : FuzzyAttribute ℝ) (x : ℝ) : ℝ := (A x : ℝ) + (B x : ℝ) + (C x : ℝ)
@[simp, grind =] theorem relNorm_apply (A B C : FuzzyAttribute ℝ) (x : ℝ) :
    relNorm A B C x = (A x : ℝ) + (B x : ℝ) + (C x : ℝ) := rfl
/-- `relNorm A B C x` is nonnegative. -/
theorem relNorm_nonneg (A B C : FuzzyAttribute ℝ) (x : ℝ) : 0 ≤ relNorm A B C x :=
  add_nonneg (add_nonneg (A x).2.1 (B x).2.1) (C x).2.1
/-- Symmetry of `relNorm` in its first two fuzzy attributes. -/
theorem relNorm_perm12 (A B C : FuzzyAttribute ℝ) (x : ℝ) :
    relNorm B A C x = relNorm A B C x := by simp only [relNorm_apply]; ring
/-- Relative Fuzzy Model subjective probability
$\mathbb{P}(x_0\text{ is } A) = \mu_A(x_0) / \|x_0\|$. -/
def relFuzzyProb (A B C : FuzzyAttribute ℝ) (x₀ : ℝ) : ℝ := (A x₀ : ℝ) / relNorm A B C x₀
@[simp, grind =] theorem relFuzzyProb_apply (A B C : FuzzyAttribute ℝ) (x₀ : ℝ) :
    relFuzzyProb A B C x₀ = (A x₀ : ℝ) / relNorm A B C x₀ := rfl
/-- `relFuzzyProb A B C x₀` is nonnegative. -/
theorem relFuzzyProb_nonneg (A B C : FuzzyAttribute ℝ) (x₀ : ℝ) :
    0 ≤ relFuzzyProb A B C x₀ := div_nonneg (A x₀).2.1 (relNorm_nonneg A B C x₀)
/-- `relFuzzyProb A B C x₀ ≤ 1`. -/
theorem relFuzzyProb_le_one (A B C : FuzzyAttribute ℝ) (x₀ : ℝ) :
    relFuzzyProb A B C x₀ ≤ 1 := by
  by_cases hn : relNorm A B C x₀ = 0
  · rw [relFuzzyProb_apply, hn, div_zero]; exact zero_le_one
  · rw [relFuzzyProb_apply, div_le_one (lt_of_le_of_ne (relNorm_nonneg A B C x₀) (Ne.symm hn)),
      relNorm_apply]; linarith [(B x₀).2.1, (C x₀).2.1]
/-- Unit-interval packaging of `relFuzzyProb A B C x₀`. -/
def relFuzzyProbUnit (A B C : FuzzyAttribute ℝ) (x₀ : ℝ) : unitInterval :=
  ⟨relFuzzyProb A B C x₀, relFuzzyProb_nonneg A B C x₀, relFuzzyProb_le_one A B C x₀⟩
@[simp, grind =] theorem coe_relFuzzyProbUnit (A B C : FuzzyAttribute ℝ) (x₀ : ℝ) :
    (relFuzzyProbUnit A B C x₀ : ℝ) = relFuzzyProb A B C x₀ := rfl
/-- Standard conditional probability in the Relative Fuzzy Model. -/
def relFuzzyCondProb (T : TNorm) (A B C : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) : ℝ :=
  stdCondProb T (relFuzzyProbUnit A B C x₀) (relFuzzyProbUnit B A C y₀)
@[simp, grind =] theorem relFuzzyCondProb_apply (T : TNorm) (A B C : FuzzyAttribute ℝ)
    (x₀ y₀ : ℝ) :
    relFuzzyCondProb T A B C x₀ y₀ =
      (T (relFuzzyProbUnit B A C y₀) (relFuzzyProbUnit A B C x₀) : ℝ) /
        relFuzzyProb A B C x₀ := rfl
/-- Under $T_{\mathrm{G}} = \min$, the Relative Fuzzy Model conditional probability coincides
with `simpleFuzzyCondProb` when $\|x_0\| = \|y_0\| > 0$. -/
theorem relFuzzyCondProb_godel_eq_simpleFuzzyCondProb (A B C : FuzzyAttribute ℝ) (x₀ y₀ : ℝ)
    (hnorm : relNorm A B C x₀ = relNorm A B C y₀) (hpos : 0 < relNorm A B C x₀) :
    relFuzzyCondProb TNorm.godel A B C x₀ y₀ = simpleFuzzyCondProb TNorm.godel A B x₀ y₀ := by
  rw [relFuzzyCondProb_apply, TNorm.coe_godel, coe_relFuzzyProbUnit, coe_relFuzzyProbUnit,
    relFuzzyProb_apply, relFuzzyProb_apply, relNorm_perm12, ← hnorm,
    min_div_div_right hpos.le, div_div_div_cancel_right₀ hpos.ne',
    simpleFuzzyCondProb_apply, TNorm.coe_godel]
/-- Counterexample showing that when $\|x_0\| \neq \|y_0\|$, `relFuzzyCondProb` under
$T_{\mathrm{G}}$ can differ from `simpleFuzzyCondProb` ($1/2 \neq 1$). -/
theorem counterexample_rfm_godel_ne_simple :
    let A : FuzzyAttribute ℝ := fun x ↦ if x = 0 then halfUnitInterval else 0
    let B : FuzzyAttribute ℝ := fun x ↦ if x = 1 then halfUnitInterval else 0
    let C : FuzzyAttribute ℝ := fun x ↦ if x = 1 then halfUnitInterval else 0
    relFuzzyCondProb TNorm.godel A B C 0 1 = 1 / 2 ∧
      simpleFuzzyCondProb TNorm.godel A B 0 1 = 1 ∧
      relFuzzyCondProb TNorm.godel A B C 0 1 ≠ simpleFuzzyCondProb TNorm.godel A B 0 1 := by
  intro A B C
  have hnorm0 : relNorm A B C 0 = 1 / 2 := by
    simp only [relNorm_apply, A, B, C, ↓reduceIte, zero_ne_one, coe_halfUnitInterval,
      Set.Icc.coe_zero]; norm_num
  have hnorm1 : relNorm B A C 1 = 1 := by
    simp only [relNorm_apply, A, B, C, ↓reduceIte, one_ne_zero, coe_halfUnitInterval,
      Set.Icc.coe_zero]; norm_num
  have h1 : relFuzzyCondProb TNorm.godel A B C 0 1 = 1 / 2 := by
    rw [relFuzzyCondProb_apply, TNorm.coe_godel, coe_relFuzzyProbUnit, coe_relFuzzyProbUnit,
      relFuzzyProb_apply, relFuzzyProb_apply, hnorm0, hnorm1]
    simp only [A, B, ↓reduceIte, coe_halfUnitInterval]; norm_num
  have h2 : simpleFuzzyCondProb TNorm.godel A B 0 1 = 1 := by
    rw [simpleFuzzyCondProb_apply, TNorm.coe_godel]
    simp only [A, B, ↓reduceIte, coe_halfUnitInterval]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end RelativeFuzzyModel

/-! ### Section 8.5: Membership Degree Scaled Model -/

section ScaledFuzzyModel

/-- Membership Degree Scaled Model subjective probability
$\mathbb{P}(x_0\text{ is } A) = \mathbb{P}(X = \mu_A(x_0) x_0)$. -/
def scaledFuzzyProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (X : Ω₀ → ℝ)
    (A : FuzzyAttribute ℝ) (x₀ : ℝ) : ℝ := P.real (X ⁻¹' {(A x₀ : ℝ) * x₀})
@[simp, grind =] theorem scaledFuzzyProb_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    scaledFuzzyProb P X A x₀ = P.real (X ⁻¹' {(A x₀ : ℝ) * x₀}) := rfl
/-- `scaledFuzzyProb P X A x₀` is nonnegative. -/
theorem scaledFuzzyProb_nonneg {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (X : Ω₀ → ℝ)
    (A : FuzzyAttribute ℝ) (x₀ : ℝ) : 0 ≤ scaledFuzzyProb P X A x₀ := measureReal_nonneg
/-- On a probability space, `scaledFuzzyProb P X A x₀ ≤ 1`. -/
theorem scaledFuzzyProb_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    scaledFuzzyProb P X A x₀ ≤ 1 := measureReal_le_one
/-- Unit-interval packaging of `scaledFuzzyProb` on a probability space. -/
def scaledFuzzyProbUnit {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) : unitInterval :=
  ⟨scaledFuzzyProb P X A x₀, scaledFuzzyProb_nonneg P X A x₀,
    scaledFuzzyProb_le_one P X A x₀⟩
@[simp, grind =] theorem coe_scaledFuzzyProbUnit {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    (scaledFuzzyProbUnit P X A x₀ : ℝ) = scaledFuzzyProb P X A x₀ := rfl
/-- Standard conditional probability in the Membership Degree Scaled Model. -/
def stdScaledCondProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm) (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) : ℝ :=
  stdCondProb T (scaledFuzzyProbUnit P X A x₀) (scaledFuzzyProbUnit P Y B y₀)
@[simp, grind =] theorem stdScaledCondProb_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm)
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X Y : Ω₀ → ℝ)
    (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    stdScaledCondProb T P X Y A B x₀ y₀ =
      (T (scaledFuzzyProbUnit P Y B y₀) (scaledFuzzyProbUnit P X A x₀) : ℝ) /
        scaledFuzzyProb P X A x₀ := rfl
/-- Non-standard conditional probability in the Membership Degree Scaled Model. -/
def nonStdScaledCondProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) : ℝ :=
  (P[|X ⁻¹' {x₀ * (A x₀ : ℝ)}]).real (Y ⁻¹' {y₀ * (B y₀ : ℝ)})
@[simp, grind =] theorem nonStdScaledCondProb_apply {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    nonStdScaledCondProb P X Y A B x₀ y₀ =
      (P[|X ⁻¹' {x₀ * (A x₀ : ℝ)}]).real (Y ⁻¹' {y₀ * (B y₀ : ℝ)}) := rfl
/-- Bayes' symmetry rule for `nonStdScaledCondProb`. -/
theorem nonStdScaledCondProb_bayes {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsFiniteMeasure P] {X Y : Ω₀ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    nonStdScaledCondProb P X Y A B x₀ y₀ * scaledFuzzyProb P X A x₀ =
      nonStdScaledCondProb P Y X B A y₀ x₀ * scaledFuzzyProb P Y B y₀ := by
  simp only [nonStdScaledCondProb_apply, scaledFuzzyProb_apply,
    mul_comm (A x₀ : ℝ) x₀, mul_comm (B y₀ : ℝ) y₀]
  rw [cond_real_inter_mul' (hX (measurableSet_singleton _)),
    cond_real_inter_mul' (hY (measurableSet_singleton _)), Set.inter_comm]

end ScaledFuzzyModel

/-! ### Section 8.6: Generalized Membership Degree Based Models -/

section GenPowerModel

/-- Pointwise exponentiated fuzzy attribute $\mu_A^{r_{x,A}}(x)$ for
$r : \alpha \to \mathbb{R}_{\ge 0}$. -/
def genPowerAttr {α : Type*} (A : FuzzyAttribute α) (r : α → ℝ) (hr : ∀ x, 0 ≤ r x) :
    FuzzyAttribute α :=
  fun x ↦ ⟨(A x : ℝ) ^ r x, Real.rpow_nonneg (A x).2.1 (r x),
    Real.rpow_le_one (A x).2.1 (A x).2.2 (hr x)⟩
@[simp, grind =] theorem coe_genPowerAttr {α : Type*} (A : FuzzyAttribute α) (r : α → ℝ)
    (hr : ∀ x, 0 ≤ r x) (x : α) : (genPowerAttr A r hr x : ℝ) = (A x : ℝ) ^ r x := rfl
/-- Constant-exponent fuzzy attribute $\mu_A^r$ for $r \ge 0$. -/
def constPowerAttr {α : Type*} (A : FuzzyAttribute α) (r : ℝ) (hr : 0 ≤ r) : FuzzyAttribute α :=
  genPowerAttr A (fun _ ↦ r) (fun _ ↦ hr)
@[simp, grind =] theorem coe_constPowerAttr {α : Type*} (A : FuzzyAttribute α) (r : ℝ)
    (hr : 0 ≤ r) (x : α) : (constPowerAttr A r hr x : ℝ) = (A x : ℝ) ^ r := rfl
/-- At constant exponent `r = 1`, `genPowerAttr A (fun _ ↦ 1)` recovers `A`. -/
theorem genPowerAttr_one {α : Type*} (A : FuzzyAttribute α) :
    genPowerAttr A (fun _ ↦ 1) (fun _ ↦ zero_le_one) = A := by
  ext x; rw [coe_genPowerAttr, Real.rpow_one]
/-- Strict concentration: $\mu_A^{r_{x,A}}(x) < \mu_A(x)$ when $0 < \mu_A(x) < 1$ and
$r_{x,A} > 1$. -/
theorem genPowerAttr_lt_of_one_lt {α : Type*} (A : FuzzyAttribute α) (r : α → ℝ)
    (hr : ∀ x, 0 ≤ r x) {x : α} (h0 : 0 < (A x : ℝ)) (h1 : (A x : ℝ) < 1) (hrx : 1 < r x) :
    (genPowerAttr A r hr x : ℝ) < (A x : ℝ) := by
  rw [coe_genPowerAttr]
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt h0 h1 hrx
/-- Strict dilation: $\mu_A(x) < \mu_A^{r_{x,A}}(x)$ when $0 < \mu_A(x) < 1$ and
$0 \le r_{x,A} < 1$. -/
theorem lt_genPowerAttr_of_lt_one {α : Type*} (A : FuzzyAttribute α) (r : α → ℝ)
    (hr : ∀ x, 0 ≤ r x) {x : α} (h0 : 0 < (A x : ℝ)) (h1 : (A x : ℝ) < 1) (hrx : r x < 1) :
    (A x : ℝ) < (genPowerAttr A r hr x : ℝ) := by
  rw [coe_genPowerAttr, Real.rpow_def_of_pos h0]
  have hlog : Real.log (A x : ℝ) < 0 := Real.log_neg h0 h1
  calc (A x : ℝ) = Real.exp (Real.log (A x : ℝ) * 1) := by rw [mul_one, Real.exp_log h0]
    _ < Real.exp (Real.log (A x : ℝ) * r x) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hrx hlog)

end GenPowerModel

/-! ### Sections 8.7 & 8.8: Generalized & Random Generalized Standard Models -/

section GenStandardModel

/-- Generalized Standard Model conditional probability
$\mathbb{P}(y_0\text{ is } B \mid x_0\text{ is } A) = T(r p_B, p_A) / p_A$ for $r \ge 0$,
$r p_B \le 1$. -/
def genStdCondProb (T : TNorm) (r : ℝ) (hr₀ : 0 ≤ r) (pA pB : unitInterval)
    (hr₁ : r * (pB : ℝ) ≤ 1) : ℝ :=
  (T ⟨r * (pB : ℝ), mul_nonneg hr₀ pB.2.1, hr₁⟩ pA : ℝ) / (pA : ℝ)
@[simp, grind =] theorem genStdCondProb_apply (T : TNorm) (r : ℝ) (hr₀ : 0 ≤ r)
    (pA pB : unitInterval) (hr₁ : r * (pB : ℝ) ≤ 1) :
    genStdCondProb T r hr₀ pA pB hr₁ =
      (T ⟨r * (pB : ℝ), mul_nonneg hr₀ pB.2.1, hr₁⟩ pA : ℝ) / (pA : ℝ) := rfl
/-- `genStdCondProb T r hr₀ pA pB hr₁` is nonnegative. -/
theorem genStdCondProb_nonneg (T : TNorm) (r : ℝ) (hr₀ : 0 ≤ r) (pA pB : unitInterval)
    (hr₁ : r * (pB : ℝ) ≤ 1) : 0 ≤ genStdCondProb T r hr₀ pA pB hr₁ :=
  div_nonneg (T _ pA).2.1 pA.2.1
/-- `genStdCondProb T r hr₀ pA pB hr₁ ≤ 1`. -/
theorem genStdCondProb_le_one (T : TNorm) (r : ℝ) (hr₀ : 0 ≤ r) (pA pB : unitInterval)
    (hr₁ : r * (pB : ℝ) ≤ 1) : genStdCondProb T r hr₀ pA pB hr₁ ≤ 1 := by
  by_cases hpA : (pA : ℝ) = 0
  · rw [genStdCondProb_apply, hpA, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne pA.2.1 (Ne.symm hpA))).mpr (T.le_right _ pA)
/-- At `r = 1`, `genStdCondProb` specializes to `stdCondProb`. -/
theorem genStdCondProb_eq_stdCondProb_one (T : TNorm) (pA pB : unitInterval) :
    genStdCondProb T 1 zero_le_one pA pB (by simpa using pB.2.2) = stdCondProb T pA pB := by
  rw [genStdCondProb_apply, stdCondProb_apply]; congr 3; exact Subtype.ext (one_mul _)
/-- Monotonicity of `genStdCondProb` in the scaling parameter `r`. -/
theorem genStdCondProb_mono_scale (T : TNorm) {r₁ r₂ : ℝ} (hr₁₀ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (pA pB : unitInterval) (hr₂₁ : r₂ * (pB : ℝ) ≤ 1) :
    genStdCondProb T r₁ hr₁₀ pA pB (le_trans (mul_le_mul_of_nonneg_right hr₁₂ pB.2.1) hr₂₁) ≤
      genStdCondProb T r₂ (le_trans hr₁₀ hr₁₂) pA pB hr₂₁ := by
  rw [genStdCondProb_apply, genStdCondProb_apply]
  refine div_le_div_of_nonneg_right (T.mono ?_ le_rfl) pA.2.1
  rw [← Subtype.coe_le_coe]; exact mul_le_mul_of_nonneg_right hr₁₂ pB.2.1
/-- Clamped total version of `genStdCondProb` defined for all `r : ℝ`. -/
def genStdCondProbClamped (T : TNorm) (r : ℝ) (pA pB : unitInterval) : ℝ :=
  stdCondProb T pA
    ⟨max 0 (min 1 (r * (pB : ℝ))), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
@[simp, grind =] theorem genStdCondProbClamped_apply (T : TNorm) (r : ℝ) (pA pB : unitInterval) :
    genStdCondProbClamped T r pA pB =
      (T ⟨max 0 (min 1 (r * (pB : ℝ))), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
        pA : ℝ) / (pA : ℝ) := rfl
/-- When `0 ≤ r` and `r * pB ≤ 1`, `genStdCondProbClamped` agrees with `genStdCondProb`. -/
theorem genStdCondProbClamped_eq_genStdCondProb (T : TNorm) {r : ℝ} (hr₀ : 0 ≤ r)
    (pA pB : unitInterval) (hr₁ : r * (pB : ℝ) ≤ 1) :
    genStdCondProbClamped T r pA pB = genStdCondProb T r hr₀ pA pB hr₁ := by
  rw [genStdCondProbClamped_apply, genStdCondProb_apply]
  refine congrArg (fun u ↦ (T u pA : ℝ) / (pA : ℝ)) (Subtype.ext ?_)
  change max 0 (min 1 (r * (pB : ℝ))) = r * (pB : ℝ)
  rw [min_eq_right hr₁, max_eq_right (mul_nonneg hr₀ pB.2.1)]
private lemma integral_bernoulli_fn {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Z : Ω₀ → ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ ({0, 1} : Finset ℝ)) (hZ1 : P.real (Z ⁻¹' {1}) = 7 / 10)
    (f : ℝ → ℝ) :
    ∫ ω, f (Z ω) ∂P = (7 / 10) * f 1 + (3 / 10) * f 0 := by
  have hZ0 : P.real (Z ⁻¹' {0}) = 3 / 10 := by
    have hcompl : Z ⁻¹' {0} = (Z ⁻¹' {1})ᶜ := by
      ext ω; have hω := hZ_mem ω; simp only [Finset.mem_insert, Finset.mem_singleton] at hω
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]; rcases hω with h | h <;> simp [h]
    rw [hcompl, probReal_compl_eq_one_sub (hZ (measurableSet_singleton 1)), hZ1]; norm_num
  have hfun : (fun ω ↦ f (Z ω)) =
      fun ω ↦ (Z ⁻¹' {1}).indicator (fun _ ↦ f 1) ω + (Z ⁻¹' {0}).indicator (fun _ ↦ f 0) ω := by
    ext ω; have hω := hZ_mem ω; simp only [Finset.mem_insert, Finset.mem_singleton] at hω
    rcases hω with h | h
    · rw [Set.indicator_of_notMem (by simp [h]), Set.indicator_of_mem (by simp [h]), zero_add, h]
    · rw [Set.indicator_of_mem (by simp [h]), Set.indicator_of_notMem (by simp [h]), add_zero, h]
  rw [hfun, integral_add ((integrable_const (f 1)).indicator (hZ (measurableSet_singleton 1)))
    ((integrable_const (f 0)).indicator (hZ (measurableSet_singleton 0))),
    integral_indicator (hZ (measurableSet_singleton 1)), setIntegral_const, smul_eq_mul,
    integral_indicator (hZ (measurableSet_singleton 0)), setIntegral_const, smul_eq_mul, hZ1, hZ0]
/-- Expected value of the random scaling factor $Z + 1$ when $Z \sim \mathrm{Bernoulli}(7/10)$. -/
theorem integral_bernoulli_scale_factor {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Z : Ω₀ → ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ ({0, 1} : Finset ℝ)) (hZ1 : P.real (Z ⁻¹' {1}) = 7 / 10) :
    ∫ ω, (Z ω + 1) ∂P = 17 / 10 := by
  rw [integral_bernoulli_fn hZ hZ_mem hZ1 (fun z ↦ z + 1)]; norm_num
/-- Expected generalized conditional probability in a Random Generalized Standard Model with
$Z \sim \mathrm{Bernoulli}(7/10)$ and $2 p_B \le 1$ (clamped formulation). -/
theorem integral_randomGenStdCondProbClamped {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Z : Ω₀ → ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ ({0, 1} : Finset ℝ)) (hZ1 : P.real (Z ⁻¹' {1}) = 7 / 10)
    (T : TNorm) (pA pB : unitInterval) (hpB : 2 * (pB : ℝ) ≤ 1) :
    ∫ ω, genStdCondProbClamped T (Z ω + 1) pA pB ∂P =
      (7 / 10) * genStdCondProb T 2 (by norm_num) pA pB hpB +
        (3 / 10) * stdCondProb T pA pB := by
  rw [integral_bernoulli_fn hZ hZ_mem hZ1 (fun z ↦ genStdCondProbClamped T (z + 1) pA pB)]
  have h2 : genStdCondProbClamped T (1 + 1) pA pB = genStdCondProb T 2 (by norm_num) pA pB hpB :=
    by rw [show (1 : ℝ) + 1 = 2 by norm_num]
       exact genStdCondProbClamped_eq_genStdCondProb T (by norm_num) pA pB hpB
  have h1 : genStdCondProbClamped T (0 + 1) pA pB = stdCondProb T pA pB := by
    rw [zero_add,
      genStdCondProbClamped_eq_genStdCondProb T zero_le_one pA pB (by simpa using pB.2.2),
      genStdCondProb_eq_stdCondProb_one]
  rw [h2, h1]
/-- Expected generalized conditional probability in a Random Generalized Standard Model with
$Z \sim \mathrm{Bernoulli}(7/10)$ and $2 p_B \le 1$. -/
theorem integral_randomGenStdCondProb {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Z : Ω₀ → ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ ({0, 1} : Finset ℝ)) (hZ1 : P.real (Z ⁻¹' {1}) = 7 / 10)
    (T : TNorm) (pA pB : unitInterval) (hpB : 2 * (pB : ℝ) ≤ 1)
    (hr₀ : ∀ ω, 0 ≤ Z ω + 1) (hr₁ : ∀ ω, (Z ω + 1) * (pB : ℝ) ≤ 1) :
    ∫ ω, genStdCondProb T (Z ω + 1) (hr₀ ω) pA pB (hr₁ ω) ∂P =
      (7 / 10) * genStdCondProb T 2 (by norm_num) pA pB hpB +
        (3 / 10) * stdCondProb T pA pB := by
  rw [show (fun ω ↦ genStdCondProb T (Z ω + 1) (hr₀ ω) pA pB (hr₁ ω)) =
    fun ω ↦ genStdCondProbClamped T (Z ω + 1) pA pB from
    funext fun ω ↦ (genStdCondProbClamped_eq_genStdCondProb T (hr₀ ω) pA pB (hr₁ ω)).symm]
  exact integral_randomGenStdCondProbClamped hZ hZ_mem hZ1 T pA pB hpB
/-- Weight function on `Fin 2` for a `Bernoulli(7/10)` distribution. -/
def bernoulli70Weight (i : Fin 2) : ℝ := if i = 1 then 7 / 10 else 3 / 10
@[simp, grind =] theorem bernoulli70Weight_apply (i : Fin 2) :
    bernoulli70Weight i = if i = 1 then 7 / 10 else 3 / 10 := rfl
/-- `bernoulli70Weight i` is nonnegative for each `i : Fin 2`. -/
theorem bernoulli70Weight_nonneg (i : Fin 2) : 0 ≤ bernoulli70Weight i := by
  fin_cases i <;> norm_num [bernoulli70Weight]
/-- The `ENNReal` weights `bernoulli70Weight` sum to `1` over `Fin 2`. -/
theorem bernoulli70Weight_sum :
    ∑ i : Fin 2, ENNReal.ofReal (bernoulli70Weight i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ bernoulli70Weight_nonneg i), Fin.sum_univ_two]
  norm_num [bernoulli70Weight]
/-- Concrete `Bernoulli(7/10)` probability measure on `Fin 2`. -/
def bernoulli70Measure : Measure (Fin 2) :=
  (PMF.ofFintype (fun i ↦ ENNReal.ofReal (bernoulli70Weight i)) bernoulli70Weight_sum).toMeasure
/-- `bernoulli70Measure` is a probability measure on `Fin 2`. -/
instance bernoulli70Measure_isProbabilityMeasure : IsProbabilityMeasure bernoulli70Measure :=
  PMF.toMeasure.isProbabilityMeasure _
/-- Concrete `Bernoulli(7/10)` random variable on `Fin 2`. -/
def bernoulli70RV (i : Fin 2) : ℝ := (i.val : ℝ)
@[simp, grind =] theorem bernoulli70RV_apply (i : Fin 2) : bernoulli70RV i = (i.val : ℝ) := rfl
/-- `bernoulli70RV` takes values in `{0, 1}`. -/
theorem bernoulli70RV_mem (i : Fin 2) : bernoulli70RV i ∈ ({0, 1} : Finset ℝ) := by
  fin_cases i <;> simp [bernoulli70RV]
/-- Under `bernoulli70Measure`, `bernoulli70RV = 1` has probability `7 / 10`. -/
theorem bernoulli70Measure_prob_one :
    bernoulli70Measure.real (bernoulli70RV ⁻¹' {1}) = 7 / 10 := by
  unfold bernoulli70Measure
  rw [toMeasure_real_ofFintype' bernoulli70Weight bernoulli70Weight_nonneg, Fin.sum_univ_two,
    Set.indicator_of_notMem (by simp [bernoulli70RV]),
    Set.indicator_of_mem (by simp [bernoulli70RV]), zero_add]; norm_num [bernoulli70Weight]
/-- Concrete verification that $\mathbb{E}(\mathrm{bernoulli70RV} + 1) = 17/10$ on
`bernoulli70Measure`. -/
theorem bernoulli70_integral_scale_factor :
    ∫ i, (bernoulli70RV i + 1) ∂bernoulli70Measure = 17 / 10 :=
  integral_bernoulli_scale_factor (measurable_of_finite bernoulli70RV) bernoulli70RV_mem
    bernoulli70Measure_prob_one

end GenStandardModel

end Papers.arxiv_2205_15016
