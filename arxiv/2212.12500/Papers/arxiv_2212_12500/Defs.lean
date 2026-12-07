module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Rational Entropy Enclosures (`arxiv-2212.12500`)

Common definitions, Sawin's entropy inequality, finite-support discrete formulation, and
certified rational dyadic-reduced `atanh` enclosures for `Real.log`, `Real.binEntropy`, and
base-2 binary entropy `binEntropy₂`, shared across the formalization of Cambie (2022),
`arXiv:2212.12500v2`.

## Main declarations

* `alpha₀`, `c₀`: optimal rational parameters `0.0356069` and `0.3823455`.
* `binEntropy₂`: base-2 binary entropy `h(p) = Real.binEntropy p / Real.log 2`, with full
  symmetry, monotonicity, concavity, and derivative API (`binEntropy₂_eq_mul_binEntropy`,
  `deriv_binEntropy₂`, `deriv2_binEntropy₂`).
* `sawinIndepArg`, `sawinDepArg`, `sawinGap`, `SawinInequality`, `SawinInequalityLe`,
  `DiscreteSawinInequality`: Sawin's combined entropy inequality (`ques:Sawin`, `eq:Sawin`) in
  both general Borel random-variable and finitely supported weight formulations.
* `ratLogLower`, `ratLogUpper`, `ratBinEntLower`, `ratBinEntUpper`, `ratBinEnt₂Lower`,
  `ratBinEnt₂Upper`: computable dyadic-reduced rational interval enclosures with exact soundness
  lemmas.

## Source correspondence

* `main.tex:113-119`: `sawinIndepArg`, `sawinDepArg`,
  `sawinGap`, `SawinInequality`, `SawinInequalityLe`, `DiscreteSawinInequality`.
* `main.tex:187, 234` (`h(p)`): `binEntropy₂`.
* `main.tex:270, 632`: `alpha₀`, `c₀`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for `thr:improvement`).
-/

public section

namespace Papers.arxiv_2212_12500

section Constants

/-- Optimal mixture parameter `α₀ = 0.0356069` from Sections 3–4 of `arXiv:2212.12500v2`. -/
@[expose] def alpha₀ : ℚ := 356069 / 10000000

/-- Claimed optimal expectation bound `c₀ = 0.3823455` from Sections 1 and 4 of
`arXiv:2212.12500v2`. -/
@[expose] def c₀ : ℚ := 3823455 / 10000000

lemma alpha₀_pos : (0 : ℝ) < (alpha₀ : ℝ) := by norm_num [alpha₀]

lemma alpha₀_lt_one : (alpha₀ : ℝ) < 1 := by norm_num [alpha₀]

lemma c₀_pos : (0 : ℝ) < (c₀ : ℝ) := by norm_num [c₀]

lemma c₀_lt_half : (c₀ : ℝ) < 1 / 2 := by norm_num [c₀]

end Constants

section BinaryEntropyBase2

open Real

/-- Base-2 binary entropy function `h(p) = -(p log₂ p + (1 - p) log₂ (1 - p))`, defined via
`Real.binEntropy p / Real.log 2`. -/
noncomputable def binEntropy₂ (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropy₂`. -/
theorem binEntropy₂_def (p : ℝ) : binEntropy₂ p = Real.binEntropy p / Real.log 2 := by
  unfold binEntropy₂; rfl

@[simp] theorem binEntropy₂_zero : binEntropy₂ 0 = 0 := by
  simp [binEntropy₂_def]

@[simp] theorem binEntropy₂_one : binEntropy₂ 1 = 0 := by
  simp [binEntropy₂_def]

@[simp] theorem binEntropy₂_two_inv : binEntropy₂ (2⁻¹) = 1 := by
  rw [binEntropy₂_def, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

@[simp] theorem binEntropy₂_one_sub (p : ℝ) : binEntropy₂ (1 - p) = binEntropy₂ p := by
  simp [binEntropy₂_def]

theorem binEntropy₂_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ binEntropy₂ p :=
  div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_nonneg one_le_two)

theorem binEntropy₂_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : 0 < binEntropy₂ p :=
  div_pos (Real.binEntropy_pos hp₀ hp₁) (Real.log_pos one_lt_two)

theorem binEntropy₂_eq_zero {p : ℝ} : binEntropy₂ p = 0 ↔ p = 0 ∨ p = 1 := by
  rw [binEntropy₂_def, div_eq_zero_iff]
  simpa [(Real.log_pos one_lt_two).ne'] using Real.binEntropy_eq_zero (p := p)

theorem binEntropy₂_le_one (p : ℝ) : binEntropy₂ p ≤ 1 := by
  rw [binEntropy₂_def, div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

theorem binEntropy₂_lt_one {p : ℝ} : binEntropy₂ p < 1 ↔ p ≠ 2⁻¹ := by
  rw [binEntropy₂_def, div_lt_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_lt_log_two

@[fun_prop] theorem binEntropy₂_continuous : Continuous binEntropy₂ := by
  rw [show binEntropy₂ = fun p ↦ Real.binEntropy p / Real.log 2 from funext binEntropy₂_def]
  fun_prop

theorem binEntropy₂_strictMonoOn : StrictMonoOn binEntropy₂ (Set.Icc 0 2⁻¹) := by
  intro x hx y hy hxy
  rw [binEntropy₂_def, binEntropy₂_def]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) (Real.log_pos one_lt_two)

theorem binEntropy₂_strictAntiOn : StrictAntiOn binEntropy₂ (Set.Icc 2⁻¹ 1) := by
  intro x hx y hy hxy
  rw [binEntropy₂_def, binEntropy₂_def]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictAntiOn hx hy hxy) (Real.log_pos one_lt_two)

theorem binEntropy₂_monoOn : MonotoneOn binEntropy₂ (Set.Icc 0 2⁻¹) :=
  binEntropy₂_strictMonoOn.monotoneOn

theorem binEntropy₂_antiOn : AntitoneOn binEntropy₂ (Set.Icc 2⁻¹ 1) :=
  binEntropy₂_strictAntiOn.antitoneOn

theorem strictConcave_binEntropy₂ : StrictConcaveOn ℝ (Set.Icc 0 1) binEntropy₂ := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [binEntropy₂_def, smul_eq_mul]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsc := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hsc
  calc a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2)
      = (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 := by ring
    _ < Real.binEntropy (a * x + b * y) / Real.log 2 := div_lt_div_of_pos_right hsc hlog

theorem concave_binEntropy₂ : ConcaveOn ℝ (Set.Icc 0 1) binEntropy₂ :=
  strictConcave_binEntropy₂.concaveOn

@[fun_prop] theorem differentiableAt_binEntropy₂ {p : ℝ} (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    DifferentiableAt ℝ binEntropy₂ p := by
  rw [show binEntropy₂ = fun x ↦ Real.binEntropy x / Real.log 2 from funext binEntropy₂_def]
  exact (Real.differentiableAt_binEntropy hp₀ hp₁).div_const (Real.log 2)

theorem hasDerivAt_binEntropy₂ {p : ℝ} (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    HasDerivAt binEntropy₂ ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
  have heq : binEntropy₂ = fun x ↦ Real.binEntropy x / Real.log 2 := funext binEntropy₂_def
  rw [heq]
  exact (Real.hasDerivAt_binEntropy hp₀ hp₁).div_const (Real.log 2)

theorem deriv_binEntropy₂ (p : ℝ) :
    deriv binEntropy₂ p = (Real.log (1 - p) - Real.log p) / Real.log 2 := by
  have heq : binEntropy₂ = fun x ↦ Real.binEntropy x / Real.log 2 := funext binEntropy₂_def
  rw [heq, deriv_div_const, Real.deriv_binEntropy]

theorem deriv2_binEntropy₂ (p : ℝ) :
    deriv^[2] binEntropy₂ p = -1 / (p * (1 - p)) / Real.log 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have h1 : deriv binEntropy₂ = fun x ↦ deriv Real.binEntropy x / Real.log 2 := by
    ext x
    rw [show binEntropy₂ = fun t ↦ Real.binEntropy t / Real.log 2 from funext binEntropy₂_def,
      deriv_div_const]
  rw [h1, deriv_div_const]
  simpa [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply] using
    congrArg (· / Real.log 2) (Real.deriv2_binEntropy (p := p))

/-- Scaling relation between base-2 binary entropy `binEntropy₂` and natural-log `Real.binEntropy`.
-/
theorem binEntropy₂_eq_mul_binEntropy (p : ℝ) :
    binEntropy₂ p = (Real.log 2)⁻¹ * Real.binEntropy p := by
  rw [binEntropy₂_def, div_eq_inv_mul]

end BinaryEntropyBase2

section SawinStatements

open MeasureTheory ProbabilityTheory

/-- Independent union probability argument `p + q - p * q` in Sawin's inequality (`eq:Sawin`). -/
def sawinIndepArg (p q : ℝ) : ℝ := p + q - p * q

/-- Dependent union probability argument `max p (max r (min (p + r) (1 / 2)))` in Sawin's
inequality (`eq:Sawin`). -/
noncomputable def sawinDepArg (p r : ℝ) : ℝ := max p (max r (min (p + r) (1 / 2)))

lemma sawinIndepArg_def (p q : ℝ) : sawinIndepArg p q = p + q - p * q := by
  unfold sawinIndepArg; rfl

lemma sawinDepArg_def (p r : ℝ) :
    sawinDepArg p r = max p (max r (min (p + r) (1 / 2))) := by
  unfold sawinDepArg; rfl

@[simp] lemma sawinIndepArg_zero_left (q : ℝ) : sawinIndepArg 0 q = q := by
  simp [sawinIndepArg_def]

@[simp] lemma sawinIndepArg_zero_right (p : ℝ) : sawinIndepArg p 0 = p := by
  simp [sawinIndepArg_def]

@[simp] lemma sawinIndepArg_one_left (q : ℝ) : sawinIndepArg 1 q = 1 := by
  simp [sawinIndepArg_def]

@[simp] lemma sawinIndepArg_one_right (p : ℝ) : sawinIndepArg p 1 = 1 := by
  simp [sawinIndepArg_def]

lemma sawinIndepArg_comm (p q : ℝ) : sawinIndepArg p q = sawinIndepArg q p := by
  simp [sawinIndepArg_def]; ring

lemma sawinIndepArg_eq_one_sub (p q : ℝ) :
    sawinIndepArg p q = 1 - (1 - p) * (1 - q) := by
  simp [sawinIndepArg_def]; ring

lemma sawinIndepArg_mem_Icc {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    sawinIndepArg p q ∈ Set.Icc 0 1 := by
  rw [sawinIndepArg_eq_one_sub]
  refine ⟨by nlinarith [hp.1, hp.2, hq.1, hq.2],
    sub_le_self _ (mul_nonneg (sub_nonneg.2 hp.2) (sub_nonneg.2 hq.2))⟩

lemma sawinDepArg_comm (p r : ℝ) : sawinDepArg p r = sawinDepArg r p := by
  simp only [sawinDepArg_def, add_comm]
  rw [← max_assoc, ← max_assoc, max_comm p r]

@[simp] lemma sawinDepArg_one_left {r : ℝ} (hr : r ≤ 1) : sawinDepArg 1 r = 1 := by
  simp only [sawinDepArg_def]
  have hmin : min (1 + r) (1 / 2 : ℝ) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  exact max_eq_left (max_le hr hmin)

@[simp] lemma sawinDepArg_one_right {p : ℝ} (hp : p ≤ 1) : sawinDepArg p 1 = 1 := by
  rw [sawinDepArg_comm]; exact sawinDepArg_one_left hp

lemma sawinDepArg_mem_Icc {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
    sawinDepArg p r ∈ Set.Icc 0 1 := by
  rw [sawinDepArg_def]
  refine ⟨le_max_of_le_left hp.1, ?_⟩
  exact max_le hp.2 (max_le hr.2 ((min_le_right _ _).trans (by norm_num)))

lemma sawinDepArg_eq_min_of_le_half {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1 / 2)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    sawinDepArg p r = min (p + r) (1 / 2) := by
  simp only [sawinDepArg_def]
  have hp_le : p ≤ min (p + r) (1 / 2) := le_min (le_add_of_nonneg_right hr₀) hp₁
  have hr_le : r ≤ min (p + r) (1 / 2) := le_min (le_add_of_nonneg_left hp₀) hr₁
  rw [max_eq_right hr_le, max_eq_right hp_le]

/-- Sawin's entropy gap `(1 - α) E[h(p + q - pq)] + α E[h(max(p, r, min(p + r, 1/2)))] - E[h(p)]`
for random variables `p, q, r : Ω → ℝ` under measure `P`. -/
noncomputable def sawinGap (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p q r : Ω → ℝ) : ℝ :=
  (1 - α) * (∫ ω, binEntropy₂ (sawinIndepArg (p ω) (q ω)) ∂P) +
    α * (∫ ω, binEntropy₂ (sawinDepArg (p ω) (r ω)) ∂P) -
      ∫ ω, binEntropy₂ (p ω) ∂P

theorem sawinGap_def (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p q r : Ω → ℝ) :
    sawinGap α P p q r =
      (1 - α) * (∫ ω, binEntropy₂ (sawinIndepArg (p ω) (q ω)) ∂P) +
        α * (∫ ω, binEntropy₂ (sawinDepArg (p ω) (r ω)) ∂P) -
          ∫ ω, binEntropy₂ (p ω) ∂P := by
  unfold sawinGap; rfl

/-- **Sawin's entropy inequality** (`ques:Sawin`, `eq:Sawin`) at mixture parameter `α` and strict
expectation bound `c`: for every probability space `(Ω, P)` and every triple of measurable
`[0, 1]`-valued random variables `p, q, r` with identical distributions, `p` and `q` independent,
and `E[p] < c`, we have `0 ≤ sawinGap α P p q r`. -/
def SawinInequality.{u} (α c : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p q r : Ω → ℝ),
    Measurable p → Measurable q → Measurable r →
    (∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ω, q ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ω, r ω ∈ Set.Icc (0 : ℝ) 1) →
    IdentDistrib p q P P → IdentDistrib p r P P → IndepFun p q P →
    ∫ ω, p ω ∂P < c →
    0 ≤ sawinGap α P p q r

/-- Definitional unfolding of `SawinInequality`. -/
theorem sawinInequality_iff.{u} (α c : ℝ) :
    SawinInequality.{u} α c ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (p q r : Ω → ℝ),
        Measurable p → Measurable q → Measurable r →
        (∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1) →
        (∀ ω, q ω ∈ Set.Icc (0 : ℝ) 1) →
        (∀ ω, r ω ∈ Set.Icc (0 : ℝ) 1) →
        IdentDistrib p q P P → IdentDistrib p r P P → IndepFun p q P →
        ∫ ω, p ω ∂P < c →
        0 ≤ sawinGap α P p q r := by
  unfold SawinInequality; rfl

/-- **Sawin's entropy inequality** with weak expectation bound `E[p] ≤ c`. -/
def SawinInequalityLe.{u} (α c : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p q r : Ω → ℝ),
    Measurable p → Measurable q → Measurable r →
    (∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ω, q ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ω, r ω ∈ Set.Icc (0 : ℝ) 1) →
    IdentDistrib p q P P → IdentDistrib p r P P → IndepFun p q P →
    ∫ ω, p ω ∂P ≤ c →
    0 ≤ sawinGap α P p q r

/-- Definitional unfolding of `SawinInequalityLe`. -/
theorem sawinInequalityLe_iff.{u} (α c : ℝ) :
    SawinInequalityLe.{u} α c ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (p q r : Ω → ℝ),
        Measurable p → Measurable q → Measurable r →
        (∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1) →
        (∀ ω, q ω ∈ Set.Icc (0 : ℝ) 1) →
        (∀ ω, r ω ∈ Set.Icc (0 : ℝ) 1) →
        IdentDistrib p q P P → IdentDistrib p r P P → IndepFun p q P →
        ∫ ω, p ω ∂P ≤ c →
        0 ≤ sawinGap α P p q r := by
  unfold SawinInequalityLe; rfl

lemma SawinInequalityLe.to_lt.{u} {α c : ℝ} (h : SawinInequalityLe.{u} α c) :
    SawinInequality.{u} α c := by
  rw [sawinInequality_iff]
  rw [sawinInequalityLe_iff] at h
  intro Ω _ P _ p q r hp hq hr hp0 hq0 hr0 hpq hpr hind hlt
  exact h P p q r hp hq hr hp0 hq0 hr0 hpq hpr hind hlt.le

/-- Sawin's gap for a finitely supported coupling `(ι, w, p, r)` with equal marginals (`p` and
`r` identically distributed under probability weights `w` and `q` an iid copy of `p`). -/
noncomputable def discreteSawinGap (α : ℝ) {ι : Type*} [Fintype ι] (w p r : ι → ℝ) : ℝ :=
  (1 - α) * (∑ i : ι, ∑ j : ι, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j))) +
    α * (∑ i : ι, w i * binEntropy₂ (sawinDepArg (p i) (r i))) -
      ∑ i : ι, w i * binEntropy₂ (p i)

theorem discreteSawinGap_def (α : ℝ) {ι : Type*} [Fintype ι] (w p r : ι → ℝ) :
    discreteSawinGap α w p r =
      (1 - α) * (∑ i : ι, ∑ j : ι, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j))) +
        α * (∑ i : ι, w i * binEntropy₂ (sawinDepArg (p i) (r i))) -
          ∑ i : ι, w i * binEntropy₂ (p i) := by
  unfold discreteSawinGap; rfl

/-- Finite-support formulation of Sawin's inequality (`SawinInequalityLe` restricted to finite
weighted sample spaces `(ι, w, p, r)` with equal marginal mass on every level `x : ℝ`). -/
def DiscreteSawinInequality.{u} (α c : ℝ) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (w p r : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, r i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x : ℝ, (Finset.univ.filter fun i ↦ p i = x).sum w =
      (Finset.univ.filter fun i ↦ r i = x).sum w) →
    (∑ i, w i * p i ≤ c) →
    0 ≤ discreteSawinGap α w p r

/-- Definitional unfolding of `DiscreteSawinInequality`. -/
theorem discreteSawinInequality_iff.{u} (α c : ℝ) :
    DiscreteSawinInequality.{u} α c ↔
      ∀ {ι : Type u} [Fintype ι] (w p r : ι → ℝ),
        (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, r i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ x : ℝ, (Finset.univ.filter fun i ↦ p i = x).sum w =
          (Finset.univ.filter fun i ↦ r i = x).sum w) →
        (∑ i, w i * p i ≤ c) →
        0 ≤ discreteSawinGap α w p r := by
  unfold DiscreteSawinInequality; rfl

/-- Boundary case `c = 0`: `DiscreteSawinInequality α 0` holds for every `α : ℝ`. -/
theorem discreteSawinInequality_zero.{u} (α : ℝ) : DiscreteSawinInequality.{u} α 0 := by
  intro ι _ w p r hw0 hw1 hp hr hmarg hexp
  have hwp0 : ∀ i, w i * p i = 0 := by
    have hsum0 : ∑ i : ι, w i * p i = 0 :=
      le_antisymm hexp (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (hp i).1)
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hw0 j) (hp j).1)).1 hsum0 i (Finset.mem_univ i)
  have hwp_or : ∀ i, w i = 0 ∨ p i = 0 := fun i ↦ mul_eq_zero.1 (hwp0 i)
  have hp_zero_sum : (Finset.univ.filter fun i ↦ p i = 0).sum w = 1 := by
    rw [← hw1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hpi
    · rfl
    · exact ((hwp_or i).resolve_right hpi).symm
  have hr_zero_sum : (Finset.univ.filter fun i ↦ r i = 0).sum w = 1 := by
    rw [← hmarg 0, hp_zero_sum]
  have hwr_or : ∀ i, w i = 0 ∨ r i = 0 := by
    have hcomp : ∑ i : ι, (if r i = 0 then (0 : ℝ) else w i) = 0 := by
      have hsplit : ∑ i : ι, w i =
          (Finset.univ.filter fun i ↦ r i = 0).sum w +
            ∑ i : ι, (if r i = 0 then (0 : ℝ) else w i) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      linarith [hw1, hr_zero_sum, hsplit]
    intro i
    by_cases hri : r i = 0
    · exact Or.inr hri
    · left
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
        split_ifs
        · exact le_rfl
        · exact hw0 j)).1 hcomp i (Finset.mem_univ i)
      simpa [hri] using hterm
  have hind0 : ∑ i : ι, ∑ j : ι, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hwp_or i with hwi | hpi
    · simp [hwi]
    · rcases hwp_or j with hwj | hpj
      · simp [hwj]
      · simp [hpi, hpj]
  have hdep0 : ∑ i : ι, w i * binEntropy₂ (sawinDepArg (p i) (r i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hwp_or i with hwi | hpi
    · simp [hwi]
    · rcases hwr_or i with hwi | hri
      · simp [hwi]
      · have hs : sawinDepArg (p i) (r i) = 0 := by
          rw [hpi, hri, sawinDepArg_def]
          norm_num
        simp [hs]
  have hent0 : ∑ i : ι, w i * binEntropy₂ (p i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hwp_or i with hwi | hpi
    · simp [hwi]
    · simp [hpi]
  rw [discreteSawinGap_def, hind0, hdep0, hent0]
  norm_num

/-- Sawin's entropy gap evaluated on a 3-point distribution supported on `{a₁, a₂, 1}` with
probabilities `(p₁, p₂, p₃)` under the optimal quantile coupling (`subsec:ver_support3`). -/
noncomputable def threePointSawinGap (α a₁ a₂ p₁ p₂ p₃ : ℝ) : ℝ :=
  let d₁ := min p₁ (1 - 2 * p₃)
  let d₂ := max 0 (1 - 2 * p₃ - p₁)
  (1 - α) * (p₁ ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
      2 * p₁ * p₂ * binEntropy₂ (sawinIndepArg a₁ a₂) +
      p₂ ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
    α * (d₁ * binEntropy₂ (min (2 * a₁) (1 / 2)) +
      d₂ * binEntropy₂ (min (2 * a₂) (1 / 2))) -
    (p₁ * binEntropy₂ a₁ + p₂ * binEntropy₂ a₂)

/-- Definitional unfolding of `threePointSawinGap`. -/
theorem threePointSawinGap_def (α a₁ a₂ p₁ p₂ p₃ : ℝ) :
    threePointSawinGap α a₁ a₂ p₁ p₂ p₃ =
      let d₁ := min p₁ (1 - 2 * p₃)
      let d₂ := max 0 (1 - 2 * p₃ - p₁)
      (1 - α) * (p₁ ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
          2 * p₁ * p₂ * binEntropy₂ (sawinIndepArg a₁ a₂) +
          p₂ ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
        α * (d₁ * binEntropy₂ (min (2 * a₁) (1 / 2)) +
          d₂ * binEntropy₂ (min (2 * a₂) (1 / 2))) -
        (p₁ * binEntropy₂ a₁ + p₂ * binEntropy₂ a₂) := by
  unfold threePointSawinGap; rfl

/-- Nonnegativity of `threePointSawinGap` across all feasible 3-point distributions on
`{a₁, a₂, 1}` with `0 ≤ a₁ ≤ 1 / 4`, `a₁ ≤ a₂ ≤ 1 / 2`, and expectation at most `c`. -/
@[expose] def ThreePointSawinBound (α c : ℝ) : Prop :=
  ∀ a₁ a₂ p₁ p₂ p₃ : ℝ,
    0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
    0 ≤ p₁ → 0 ≤ p₂ → 0 ≤ p₃ →
    p₁ + p₂ + p₃ = 1 →
    p₁ * a₁ + p₂ * a₂ + p₃ ≤ c →
    0 ≤ threePointSawinGap α a₁ a₂ p₁ p₂ p₃

/-- Definitional unfolding of `ThreePointSawinBound`. -/
theorem threePointSawinBound_iff (α c : ℝ) :
    ThreePointSawinBound α c ↔
      ∀ a₁ a₂ p₁ p₂ p₃ : ℝ,
        0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
        0 ≤ p₁ → 0 ≤ p₂ → 0 ≤ p₃ →
        p₁ + p₂ + p₃ = 1 →
        p₁ * a₁ + p₂ * a₂ + p₃ ≤ c →
        0 ≤ threePointSawinGap α a₁ a₂ p₁ p₂ p₃ := by
  unfold ThreePointSawinBound; rfl

end SawinStatements

section RationalLogEnclosures

/-- Partial sum `∑_{i < n} x^(2i+1) / (2i+1)` approximating `atanh x = (1/2) log((1+x)/(1-x))`. -/
@[expose] def ratAtanhSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => ratAtanhSum x n + x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)

/-- Computable lower bound for `Real.log 2` using `x = 1/3` in the `atanh` series. -/
@[expose] def ratLogTwoLower (n : ℕ) : ℚ :=
  2 * ratAtanhSum (1 / 3) n

/-- Computable upper bound for `Real.log 2` using `x = 1/3` in the `atanh` series. -/
@[expose] def ratLogTwoUpper (n : ℕ) : ℚ :=
  2 * (ratAtanhSum (1 / 3) n + (1 / 3 : ℚ) ^ (2 * n + 1) / (1 - (1 / 3 : ℚ) ^ 2))

/-- Dyadic exponent `k : ℤ` such that `1 ≤ y * 2^(-k) < 2` for `0 < y : ℚ`. -/
@[expose] def ratScalePow2 (y : ℚ) : ℤ :=
  let k0 : ℤ := (Nat.log 2 y.num.natAbs : ℤ) - (Nat.log 2 y.den : ℤ)
  if y * (2 : ℚ) ^ (-k0) < 1 then k0 - 1 else k0

/-- Computable rational lower bound for `Real.log (y : ℝ)` (`0 < y`). -/
@[expose] def ratLogLower (y : ℚ) (n : ℕ) : ℚ :=
  let k := ratScalePow2 y
  let m := y * (2 : ℚ) ^ (-k)
  let x := (m - 1) / (m + 1)
  let log2B := if 0 ≤ k then ratLogTwoLower n else ratLogTwoUpper n
  (k : ℚ) * log2B + 2 * ratAtanhSum x n

/-- Computable rational upper bound for `Real.log (y : ℝ)` (`0 < y`). -/
@[expose] def ratLogUpper (y : ℚ) (n : ℕ) : ℚ :=
  let k := ratScalePow2 y
  let m := y * (2 : ℚ) ^ (-k)
  let x := (m - 1) / (m + 1)
  let log2B := if 0 ≤ k then ratLogTwoUpper n else ratLogTwoLower n
  (k : ℚ) * log2B + 2 * (ratAtanhSum x n + x ^ (2 * n + 1) / (1 - x ^ 2))

/-- Computable rational lower bound for `Real.binEntropy (p : ℝ)`. -/
@[expose] def ratBinEntLower (p : ℚ) (n : ℕ) : ℚ :=
  if 0 < p ∧ p < 1 then
    max 0 (-(p * ratLogUpper p n + (1 - p) * ratLogUpper (1 - p) n))
  else 0

/-- Computable rational upper bound for `Real.binEntropy (p : ℝ)`. -/
@[expose] def ratBinEntUpper (p : ℚ) (n : ℕ) : ℚ :=
  if 0 < p ∧ p < 1 then
    -(p * ratLogLower p n + (1 - p) * ratLogLower (1 - p) n)
  else 0

/-- Computable rational lower bound for `binEntropy₂ (p : ℝ)`. -/
@[expose] def ratBinEnt₂Lower (p : ℚ) (n : ℕ) : ℚ :=
  ratBinEntLower p n / ratLogTwoUpper n

/-- Computable rational upper bound for `binEntropy₂ (p : ℝ)`. -/
@[expose] def ratBinEnt₂Upper (p : ℚ) (n : ℕ) : ℚ :=
  if 0 < n then ratBinEntUpper p n / ratLogTwoLower n else 1

private lemma ratAtanhSum_eq_sum (x : ℚ) (n : ℕ) :
    ratAtanhSum x n = ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) := by
  induction n with
  | zero => simp [ratAtanhSum]
  | succ n ih => rw [ratAtanhSum, ih, Finset.sum_range_succ]

private lemma ratAtanhSum_cast (x : ℚ) (n : ℕ) :
    ((ratAtanhSum x n : ℚ) : ℝ) =
      ∑ i ∈ Finset.range n, (x : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  rw [ratAtanhSum_eq_sum]
  simp

theorem ratLogTwoLower_le_log_two (n : ℕ) :
    (ratLogTwoLower n : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) n
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [hdiv] at h
  rw [ratLogTwoLower, Rat.cast_mul, Rat.cast_ofNat, ratAtanhSum_cast]
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  linarith

theorem log_two_le_ratLogTwoUpper (n : ℕ) :
    Real.log 2 ≤ (ratLogTwoUpper n : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) n
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [hdiv] at h
  rw [ratLogTwoUpper, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, ratAtanhSum_cast]
  push_cast
  linarith

theorem ratLogTwoLower_pos {n : ℕ} (hn : 0 < n) : (0 : ℚ) < ratLogTwoLower n := by
  rw [ratLogTwoLower]
  refine mul_pos (by norm_num) ?_
  rw [ratAtanhSum_eq_sum, ← Finset.insert_erase (Finset.mem_range.2 hn)]
  have h0 : (0 : ℚ) < (1 / 3 : ℚ) ^ (2 * 0 + 1) / ((2 * 0 + 1 : ℕ) : ℚ) := by norm_num
  have hrest : (0 : ℚ) ≤
      ∑ i ∈ (Finset.range n).erase 0, (1 / 3 : ℚ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  rw [Finset.sum_insert (Finset.notMem_erase 0 _)]
  linarith

private lemma ratScalePow2_spec {y : ℚ} (hy : 0 < y) :
    let k := ratScalePow2 y
    1 ≤ y * (2 : ℚ) ^ (-k) ∧ y * (2 : ℚ) ^ (-k) < 2 := by
  have hnum_pos : 0 < y.num := Rat.num_pos.2 hy
  have hnum_ne : y.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hnum_pos.ne'
  have hden_ne : y.den ≠ 0 := y.den_nz
  set b₁ := Nat.log 2 y.num.natAbs
  set b₂ := Nat.log 2 y.den
  have hnumCast : ((y.num.natAbs : ℕ) : ℚ) = (y.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have h1_le : (2 : ℚ) ^ b₁ ≤ (y.num : ℚ) := by
    have hnat : 2 ^ b₁ ≤ y.num.natAbs := Nat.pow_log_le_self 2 hnum_ne
    have : ((2 ^ b₁ : ℕ) : ℚ) ≤ ((y.num.natAbs : ℕ) : ℚ) := Nat.cast_le.2 hnat
    rw [hnumCast] at this
    simpa using this
  have h1_lt : (y.num : ℚ) < (2 : ℚ) ^ (b₁ + 1) := by
    have hnat : y.num.natAbs < 2 ^ (b₁ + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have : ((y.num.natAbs : ℕ) : ℚ) < ((2 ^ (b₁ + 1) : ℕ) : ℚ) := Nat.cast_lt.2 hnat
    rw [hnumCast] at this
    simpa using this
  have h2_le : (2 : ℚ) ^ b₂ ≤ (y.den : ℚ) := by
    have : ((2 ^ b₂ : ℕ) : ℚ) ≤ (y.den : ℚ) := Nat.cast_le.2 (Nat.pow_log_le_self 2 hden_ne)
    simpa using this
  have h2_lt : (y.den : ℚ) < (2 : ℚ) ^ (b₂ + 1) := by
    have : (y.den : ℚ) < ((2 ^ (b₂ + 1) : ℕ) : ℚ) :=
      Nat.cast_lt.2 (Nat.lt_pow_succ_log_self one_lt_two _)
    simpa using this
  have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hden_pos : (0 : ℚ) < (y.den : ℚ) := Nat.cast_pos.2 y.pos
  let k0 : ℤ := (b₁ : ℤ) - (b₂ : ℤ)
  have hm0_gt : (1 / 2 : ℚ) < y * (2 : ℚ) ^ (-k0) := by
    rw [hy_eq, div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    have hp1 : (2 : ℚ) ^ (-k0) * (2 : ℚ) ^ b₁ = (2 : ℚ) ^ b₂ := by
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      rw [show (-k0 : ℤ) = (b₂ : ℤ) - (b₁ : ℤ) by omega,
        show (2 : ℚ) ^ b₁ = (2 : ℚ) ^ (b₁ : ℤ) from (zpow_natCast 2 b₁).symm,
        ← zpow_add₀ h2ne, show (b₂ : ℤ) - (b₁ : ℤ) + (b₁ : ℤ) = (b₂ : ℤ) by omega, zpow_natCast]
    have hmul : (2 : ℚ) ^ (-k0) * (2 : ℚ) ^ b₁ ≤ (y.num : ℚ) * (2 : ℚ) ^ (-k0) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1_le (by positivity)
    have hlt2 : (1 / 2 : ℚ) * (y.den : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ (b₂ + 1) :=
      mul_lt_mul_of_pos_left h2_lt (by norm_num)
    have hrw : (1 / 2 : ℚ) * (2 : ℚ) ^ (b₂ + 1) = (2 : ℚ) ^ b₂ := by
      rw [pow_succ]; ring
    linarith
  have hm0_lt : y * (2 : ℚ) ^ (-k0) < 2 := by
    rw [hy_eq, div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    have hp1 : (2 : ℚ) ^ (b₁ + 1 : ℕ) * (2 : ℚ) ^ (-k0) = 2 * (2 : ℚ) ^ b₂ := by
      rw [← zpow_natCast, ← zpow_add₀ h2ne,
        show ((b₁ + 1 : ℕ) : ℤ) + (-k0) = (b₂ : ℤ) + 1 by omega,
        zpow_add₀ h2ne, zpow_one, zpow_natCast]
      ring
    have hmul : (y.num : ℚ) * (2 : ℚ) ^ (-k0) < (2 : ℚ) ^ (b₁ + 1 : ℕ) * (2 : ℚ) ^ (-k0) :=
      mul_lt_mul_of_pos_right h1_lt (by positivity)
    have hle2 : 2 * (2 : ℚ) ^ b₂ ≤ 2 * (y.den : ℚ) := mul_le_mul_of_nonneg_left h2_le (by norm_num)
    linarith
  dsimp only [ratScalePow2]
  split_ifs with hlt
  · have hm_eq : y * (2 : ℚ) ^ (-(k0 - 1)) = 2 * (y * (2 : ℚ) ^ (-k0)) := by
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      rw [show -(k0 - 1) = 1 + (-k0) by omega, zpow_add₀ h2ne, zpow_one]; ring
    rw [hm_eq]
    exact ⟨by linarith, by linarith⟩
  · exact ⟨not_lt.1 hlt, hm0_lt⟩

private lemma ratLog_aux {y : ℚ} (hy : 0 < y) :
    let k := ratScalePow2 y
    let m := y * (2 : ℚ) ^ (-k)
    let x := (m - 1) / (m + 1)
    0 ≤ x ∧ x < 1 / 3 ∧
      (1 + (x : ℝ)) / (1 - (x : ℝ)) = (m : ℝ) ∧
      Real.log (y : ℝ) = (k : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
  obtain ⟨hm1, hm2⟩ := ratScalePow2_spec hy
  set k := ratScalePow2 y
  set m := y * (2 : ℚ) ^ (-k)
  set x := (m - 1) / (m + 1)
  have hm_pos : (0 : ℚ) < m := by linarith
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.2 hm1) (by linarith)
  have hx13 : x < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Rat.cast_pos.2 hm_pos
  have h1x : (1 + (x : ℝ)) / (1 - (x : ℝ)) = (m : ℝ) := by
    have hx_eq : (x : ℝ) = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by push_cast [x]; rfl
    rw [hx_eq]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hm1_ne]
    ring
  have hlog_eq : Real.log (y : ℝ) = (k : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    have hym : (y : ℝ) = (2 : ℝ) ^ k * (m : ℝ) := by
      have hm_cast : (m : ℝ) = (y : ℝ) * (2 : ℝ) ^ (-k) := by push_cast [m]; rfl
      rw [hm_cast, ← mul_assoc, mul_comm ((2 : ℝ) ^ k) _, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
    rw [hym, Real.log_mul (zpow_ne_zero _ (by norm_num)) hm_real_pos.ne', Real.log_zpow]
  exact ⟨hx0, hx13, h1x, hlog_eq⟩

theorem ratLogLower_le_log {y : ℚ} (hy : 0 < y) (n : ℕ) :
    (ratLogLower y n : ℝ) ≤ Real.log (y : ℝ) := by
  obtain ⟨hx0, hx13, h1x, hlog_eq⟩ := ratLog_aux hy
  set k := ratScalePow2 y
  set m := y * (2 : ℚ) ^ (-k)
  set x := (m - 1) / (m + 1)
  have hser := Real.sum_range_le_log_div (Rat.cast_nonneg.2 hx0)
    ((Rat.cast_lt.2 hx13).trans (by norm_num)) n
  rw [h1x] at hser
  have hmul : 2 * (ratAtanhSum x n : ℝ) ≤ Real.log (m : ℝ) := by
    rw [ratAtanhSum_cast]
    have h2 := mul_le_mul_of_nonneg_left hser (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  rw [ratLogLower, hlog_eq]
  split_ifs with hk
  · have hkl2 : (k : ℝ) * (ratLogTwoLower n : ℝ) ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (ratLogTwoLower_le_log_two n) (Int.cast_nonneg hk)
    push_cast
    dsimp only [k, m, x] at hmul hkl2
    linarith
  · have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hk).le
    have hkl2 : (k : ℝ) * (ratLogTwoUpper n : ℝ) ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonpos_left (log_two_le_ratLogTwoUpper n) hk_le
    push_cast
    dsimp only [k, m, x] at hmul hkl2
    linarith

theorem log_le_ratLogUpper {y : ℚ} (hy : 0 < y) (n : ℕ) :
    Real.log (y : ℝ) ≤ (ratLogUpper y n : ℝ) := by
  obtain ⟨hx0, hx13, h1x, hlog_eq⟩ := ratLog_aux hy
  set k := ratScalePow2 y
  set m := y * (2 : ℚ) ^ (-k)
  set x := (m - 1) / (m + 1)
  have hser := Real.log_div_le_sum_range_add (Rat.cast_nonneg.2 hx0)
    ((Rat.cast_lt.2 hx13).trans (by norm_num)) n
  rw [h1x] at hser
  have hmul : Real.log (m : ℝ) ≤
      2 * ((ratAtanhSum x n : ℝ) + (x : ℝ) ^ (2 * n + 1) / (1 - (x : ℝ) ^ 2)) := by
    rw [ratAtanhSum_cast]
    linarith
  have hq : ratLogUpper y n = (k : ℚ) *
      (if 0 ≤ k then ratLogTwoUpper n else ratLogTwoLower n) +
      2 * (ratAtanhSum x n + x ^ (2 * n + 1) / (1 - x ^ 2)) := rfl
  have hr : (ratLogUpper y n : ℝ) = (k : ℝ) *
      ((if 0 ≤ k then ratLogTwoUpper n else ratLogTwoLower n : ℚ) : ℝ) +
      2 * ((ratAtanhSum x n : ℝ) + (x : ℝ) ^ (2 * n + 1) / (1 - (x : ℝ) ^ 2)) := by
    have hcr := congrArg ((↑) : ℚ → ℝ) hq
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_div,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_one] using hcr
  rw [hr, hlog_eq]
  split_ifs with hk
  · have hkl2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (ratLogTwoUpper n : ℝ) :=
      mul_le_mul_of_nonneg_left (log_two_le_ratLogTwoUpper n) (Int.cast_nonneg hk)
    exact add_le_add hkl2 hmul
  · have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hk).le
    have hkl2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (ratLogTwoLower n : ℝ) :=
      mul_le_mul_of_nonpos_left (ratLogTwoLower_le_log_two n) hk_le
    exact add_le_add hkl2 hmul

theorem ratBinEntLower_nonneg (p : ℚ) (n : ℕ) : (0 : ℚ) ≤ ratBinEntLower p n := by
  rw [ratBinEntLower]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem ratBinEntLower_le_binEntropy {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (ratBinEntLower p n : ℝ) ≤ Real.binEntropy (p : ℝ) := by
  rw [ratBinEntLower]
  have hp0r : (0 : ℝ) ≤ (p : ℝ) := Rat.cast_nonneg.2 hp0
  have hp1r : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hnn : 0 ≤ Real.binEntropy (p : ℝ) := Real.binEntropy_nonneg hp0r hp1r
  split_ifs with hp
  · have hu1 := log_le_ratLogUpper hp.1 n
    have hu2 := log_le_ratLogUpper (sub_pos.2 hp.2) n
    rw [Rat.cast_sub, Rat.cast_one] at hu2
    have hbin : Real.binEntropy (p : ℝ) =
        -((p : ℝ) * Real.log (p : ℝ) + (1 - (p : ℝ)) * Real.log (1 - (p : ℝ))) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      ring
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_one]
    refine max_le hnn ?_
    rw [hbin]
    nlinarith
  · simpa using hnn

theorem binEntropy_le_ratBinEntUpper (p : ℚ) (n : ℕ) :
    Real.binEntropy (p : ℝ) ≤ (ratBinEntUpper p n : ℝ) := by
  rw [ratBinEntUpper]
  split_ifs with hp
  · have hl1 := ratLogLower_le_log hp.1 n
    have hl2 := ratLogLower_le_log (sub_pos.2 hp.2) n
    rw [Rat.cast_sub, Rat.cast_one] at hl2
    have hp0r : (0 : ℝ) ≤ (p : ℝ) := (Rat.cast_pos.2 hp.1).le
    have hp1r : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.2 (by exact_mod_cast hp.2.le)
    have hbin : Real.binEntropy (p : ℝ) =
        -((p : ℝ) * Real.log (p : ℝ) + (1 - (p : ℝ)) * Real.log (1 - (p : ℝ))) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      ring
    push_cast
    rw [hbin]
    nlinarith
  · push Not at hp
    rw [Rat.cast_zero]
    rcases le_or_gt p 0 with hp0 | hp0
    · exact Real.binEntropy_nonpos_of_nonpos (Rat.cast_nonpos.2 hp0)
    · exact Real.binEntropy_nonpos_of_one_le (by exact_mod_cast (hp hp0))

theorem ratBinEnt₂Lower_le_binEntropy₂ {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (ratBinEnt₂Lower p n : ℝ) ≤ binEntropy₂ (p : ℝ) := by
  rw [ratBinEnt₂Lower, Rat.cast_div, binEntropy₂_def]
  have hlow : (0 : ℝ) ≤ (ratBinEntLower p n : ℝ) := Rat.cast_nonneg.2 (ratBinEntLower_nonneg p n)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu := log_two_le_ratLogTwoUpper n
  calc ((ratBinEntLower p n : ℝ) / (ratLogTwoUpper n : ℝ))
      ≤ (ratBinEntLower p n : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_left hlow hlog hu
    _ ≤ Real.binEntropy (p : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right (ratBinEntLower_le_binEntropy hp0 hp1 n) hlog.le

theorem binEntropy₂_le_ratBinEnt₂Upper {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (hn : 0 < n) : binEntropy₂ (p : ℝ) ≤ (ratBinEnt₂Upper p n : ℝ) := by
  rw [ratBinEnt₂Upper, ite_eq_left_iff.2 (fun h ↦ absurd hn h), Rat.cast_div, binEntropy₂_def]
  have hnn : 0 ≤ Real.binEntropy (p : ℝ) :=
    Real.binEntropy_nonneg (Rat.cast_nonneg.2 hp0) (by exact_mod_cast hp1)
  have hpos2 : (0 : ℝ) < (ratLogTwoLower n : ℝ) := Rat.cast_pos.2 (ratLogTwoLower_pos hn)
  have hl := ratLogTwoLower_le_log_two n
  calc Real.binEntropy (p : ℝ) / Real.log 2
      ≤ Real.binEntropy (p : ℝ) / (ratLogTwoLower n : ℝ) :=
        div_le_div_of_nonneg_left hnn hpos2 hl
    _ ≤ (ratBinEntUpper p n : ℝ) / (ratLogTwoLower n : ℝ) :=
        div_le_div_of_nonneg_right (binEntropy_le_ratBinEntUpper p n) hpos2.le

end RationalLogEnclosures

end Papers.arxiv_2212_12500
