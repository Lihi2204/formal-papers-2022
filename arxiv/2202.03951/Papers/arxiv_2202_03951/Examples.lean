module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "On Sibson's $\alpha$-Mutual Information", arXiv:2202.03951
   (v1), https://arxiv.org/abs/2202.03951. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2202_03951.Defs
import PaperLib.MeasureTheory.Integral.NegativeMinkowski
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Examples of Negative-Order Sibson $\alpha$-Mutual Information (`arXiv:2202.03951v1`)

This module formalizes Examples 1–3 from Section IV of Amedeo Roberto Esposito, Adrien
Vandenbroucque, and Michael Gastpar, *"On Sibson's $\alpha$-Mutual Information"*
(`arXiv:2202.03951v1`), proved under standard Lean axioms:

1. **Example 1 — Doubly Symmetric Binary Source** (`conference_041818.tex:324-330`):
   uniqueness of the joint law from uniform binary marginals $X, Y \sim \mathrm{Ber}(1/2)$ and
   crossover probability $\mathbb{P}(Y \ne X) = \delta$ (`jointLaw_eq_dsbsMeasure`), and exact
   negative-order evaluation $I_\alpha(X, Y) = I_\alpha(Y, X) = -d_\alpha(\delta \Vert 1/2)$ for
   $0 < \delta < 1$ and $\alpha < 0$ (`negSibsonMI_dsbsMeasure`, `rvNegSibsonMI_dsbs`,
   `rvNegSibsonMI_dsbs_comm`).
2. **Example 2 — Binary Erasure Channel** (,
   `conference_041818.tex:331-346`):
   exact negative-order evaluations $I_\alpha(X, Y) = -\frac{\alpha}{\alpha - 1}\log \delta$ and
   $I_\alpha(Y, X) = \infty$ for $0 < \delta < 1$ and $\alpha < 0$ (`negSibsonMI_becJointMeasure`,
   `negSibsonMI_becJointMeasure_swap`, `negSibsonMI_becJointMeasure_ne_swap`), a concrete
   counterexample showing the unadjusted positive-order copy-paste expressions in Equations
   (24)–(25) take strictly negative values at $\delta = 1/2, \alpha = -1$
   (`bec_unadjusted_formula_neg_counterexample`), and the positive-order ($\alpha > 0, \alpha \ne
   1$) Verdú BEC formulas (`posSibsonMI_becJointMeasure`, `posSibsonMI_becJointMeasure_swap`).
3. **Example 3 — Additive Gaussian Noise Channel** (`conference_041818.tex:347-353`):
   for independent $X \sim \mathcal{N}(0, \sigma_X^2)$ and $N \sim \mathcal{N}(0, \sigma_N^2)$,
   $I_\alpha(X, X + N) = -\frac{1}{2}\log(1 + \alpha \sigma_X^2 / \sigma_N^2)$ in the subcritical
   regime $-\sigma_N^2 / \sigma_X^2 < \alpha < 0$ (`rvNegSibsonMI_gaussian_add`) and
   $I_\alpha(X, X + N) = \infty$ when $\alpha \le -\sigma_N^2 / \sigma_X^2$
   (`rvNegSibsonMI_gaussian_add_of_le`).

## Formalization Notes

In Example 2 (`conference_041818.tex:341-345`), Equations (24)–(25) negate Verdú's positive-order
BEC formulas without accounting for $0^\alpha = +\infty$ when $\alpha < 0$ on the zero-transition
pairs $(x, y) \in \{(0, 1), (1, 0)\}$; at $\delta = 1/2, \alpha = -1$, Equations (24)–(25)
evaluate to $-\frac{1}{2}\log_2(5/2) < 0$ and $\frac{1}{2}\log_2(5/8) < 0$, violating non-negativity
(`Theorem 3, Property 1`). Under Definition 3, the exact values for $0 < \delta < 1$ and
$\alpha < 0$ are $I_\alpha(X, Y) = -\frac{\alpha}{\alpha - 1}\log \delta$ (or $\log_2 \delta$ in
bits) and $I_\alpha(Y, X) = +\infty$. See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_03951

private lemma ereal_coe_mul_le_of_nonpos {c : ℝ} (hc : c ≤ 0) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * y ≤ (c : EReal) * x := by
  have h1 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (neg_nonneg.2 hc))
  rwa [EReal.coe_neg, EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff] at h1

private lemma measure_ext_of_singleton {A : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] {μ ν : Measure A} (h : ∀ a : A, μ {a} = ν {a}) : μ = ν := by
  ext s hs
  rw [← Measure.tsum_indicator_apply_singleton μ s hs,
    ← Measure.tsum_indicator_apply_singleton ν s hs]
  exact tsum_congr fun a ↦ by by_cases ha : a ∈ s <;> simp [ha, h a]

private lemma compProd_singleton {A B : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ] (a : A) (b : B) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [Measure.compProd_apply (.singleton (a, b)), lintegral_countable']
  rw [tsum_eq_single a]
  · rw [show Prod.mk a ⁻¹' ({(a, b)} : Set (A × B)) = {b} by ext b'; simp [Prod.ext_iff], mul_comm]
  · intro a' ha'
    rw [show Prod.mk a' ⁻¹' ({(a, b)} : Set (A × B)) = ∅ by
      ext b'; simp [Prod.ext_iff, ha'], measure_empty, zero_mul]

/-! ### Example 1: Doubly Symmetric Binary Source (`conference_041818.tex:324-330`) -/

section Example1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Binary $\alpha$-divergence $d_\alpha(p \Vert q) = \frac{1}{\alpha - 1}
\log(p^\alpha q^{1 - \alpha} + (1 - p)^\alpha (1 - q)^{1 - \alpha})$
(`conference_041818.tex:329`). -/
noncomputable def binaryRenyiDiv (α p q : ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α))

/-- Definitional unfolding of `binaryRenyiDiv`. -/
theorem binaryRenyiDiv_def (α p q : ℝ) :
    binaryRenyiDiv α p q =
      (α - 1)⁻¹ * Real.log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) := (rfl)

/-- Symmetric Bernoulli measure $\mathrm{Ber}(1/2)$ on `Bool`. -/
noncomputable def berHalf : Measure Bool :=
  Measure.sum fun b : Bool ↦ ENNReal.ofReal (1 / 2) • Measure.dirac b

/-- Definitional unfolding of `berHalf`. -/
theorem berHalf_def :
    berHalf = Measure.sum fun b : Bool ↦ ENNReal.ofReal (1 / 2) • Measure.dirac b := (rfl)

/-- Each atom of `berHalf` has mass `1 / 2`. -/
@[simp, grind =]
theorem berHalf_singleton (b : Bool) : berHalf {b} = ENNReal.ofReal (1 / 2) :=
  Measure.sum_smul_dirac_singleton

/-- `berHalf` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_berHalf : IsProbabilityMeasure berHalf := ⟨by
  rw [berHalf_def, Measure.sum_fintype]
  simp only [Fintype.sum_bool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

/-- Joint measure on `Bool × Bool` of a doubly symmetric binary source with crossover probability
$\delta \in [0, 1]$ (`Example 1`, `conference_041818.tex:325`). -/
noncomputable def dsbsMeasure (δ : ℝ) : Measure (Bool × Bool) :=
  Measure.sum fun p : Bool × Bool ↦
    ENNReal.ofReal (if p.2 = p.1 then (1 - δ) / 2 else δ / 2) • Measure.dirac p

/-- Definitional unfolding of `dsbsMeasure`. -/
theorem dsbsMeasure_def (δ : ℝ) :
    dsbsMeasure δ = Measure.sum fun p : Bool × Bool ↦
      ENNReal.ofReal (if p.2 = p.1 then (1 - δ) / 2 else δ / 2) • Measure.dirac p := (rfl)

/-- Singleton masses of `dsbsMeasure δ`. -/
@[simp, grind =]
theorem dsbsMeasure_singleton (δ : ℝ) (p : Bool × Bool) :
    dsbsMeasure δ {p} = ENNReal.ofReal (if p.2 = p.1 then (1 - δ) / 2 else δ / 2) :=
  Measure.sum_smul_dirac_singleton

/-- For $0 \le \delta \le 1$, `dsbsMeasure δ` is a probability measure. -/
theorem isProbabilityMeasure_dsbsMeasure {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (dsbsMeasure δ) := ⟨by
  rw [dsbsMeasure_def, Measure.sum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false]
  repeat rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show (1 - δ) / 2 + δ / 2 + (δ / 2 + (1 - δ) / 2) = 1 by ring, ENNReal.ofReal_one]⟩

/-- First marginal of `dsbsMeasure δ` is `berHalf` for $0 \le \delta \le 1$. -/
@[simp, grind =]
theorem fst_dsbsMeasure {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (dsbsMeasure δ).fst = berHalf := by
  refine measure_ext_of_singleton fun b ↦ ?_
  cases b
  · rw [Measure.fst_apply (.singleton _), berHalf_singleton,
      show Prod.fst ⁻¹' ({false} : Set Bool) = {(false, false)} ∪ {(false, true)} by
        ext ⟨u, v⟩; cases u <;> cases v <;> simp,
      measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
      dsbsMeasure_singleton, dsbsMeasure_singleton]
    simp only [↓reduceIte, Bool.true_eq_false]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  · rw [Measure.fst_apply (.singleton _), berHalf_singleton,
      show Prod.fst ⁻¹' ({true} : Set Bool) = {(true, false)} ∪ {(true, true)} by
        ext ⟨u, v⟩; cases u <;> cases v <;> simp,
      measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
      dsbsMeasure_singleton, dsbsMeasure_singleton]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

/-- Coordinate swap leaves `dsbsMeasure δ` invariant. -/
@[simp, grind =]
theorem map_swap_dsbsMeasure (δ : ℝ) : (dsbsMeasure δ).map Prod.swap = dsbsMeasure δ := by
  refine measure_ext_of_singleton fun ⟨b₁, b₂⟩ ↦ ?_
  rw [Measure.map_apply measurable_swap (.singleton _),
    show Prod.swap ⁻¹' ({(b₁, b₂)} : Set (Bool × Bool)) = {(b₂, b₁)} by
      ext ⟨u, v⟩; simp [Prod.ext_iff, and_comm],
    dsbsMeasure_singleton, dsbsMeasure_singleton]
  cases b₁ <;> cases b₂ <;> rfl

/-- Second marginal of `dsbsMeasure δ` is `berHalf` for $0 \le \delta \le 1$. -/
@[simp, grind =]
theorem snd_dsbsMeasure {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (dsbsMeasure δ).snd = berHalf := by
  have : (dsbsMeasure δ).snd = ((dsbsMeasure δ).map Prod.swap).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  rw [this, map_swap_dsbsMeasure, fst_dsbsMeasure hδ0 hδ1]

/-- Crossover probability under `dsbsMeasure δ` equals $\delta$ for $0 \le \delta$. -/
@[simp, grind =]
theorem dsbsMeasure_ne_event {δ : ℝ} (hδ0 : 0 ≤ δ) :
    dsbsMeasure δ {p : Bool × Bool | p.2 ≠ p.1} = ENNReal.ofReal δ := by
  have hev : {p : Bool × Bool | p.2 ≠ p.1} = {(false, true)} ∪ {(true, false)} := by
    ext ⟨u, v⟩; cases u <;> cases v <;> simp
  rw [hev, measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
    dsbsMeasure_singleton, dsbsMeasure_singleton]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

/-- **Uniqueness of the doubly symmetric binary joint law**: any two random variables
$X, Y \sim \mathrm{Ber}(1/2)$ with $\mathbb{P}(Y \ne X) = \delta$ ($0 \le \delta$) have
joint law `dsbsMeasure δ`. -/
theorem jointLaw_eq_dsbsMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv Y_rv : Ω → Bool} (hX : HasLaw X_rv berHalf P) (hY : HasLaw Y_rv berHalf P)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hne : P {ω | Y_rv ω ≠ X_rv ω} = ENNReal.ofReal δ) :
    jointLaw P X_rv Y_rv = dsbsMeasure δ := by
  let J : Measure (Bool × Bool) := jointLaw P X_rv Y_rv
  have hXY_ae : AEMeasurable (fun ω ↦ (X_rv ω, Y_rv ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have hJ_prob : IsProbabilityMeasure J := ⟨by
    dsimp only [J]; rw [jointLaw_def, Measure.map_apply_of_aemeasurable hXY_ae MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hJ_fst : J.fst = berHalf := by
    dsimp only [J]; rw [Measure.fst, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY_ae]; exact hX.map_eq
  have hJ_snd : J.snd = berHalf := by
    dsimp only [J]; rw [Measure.snd, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY_ae]; exact hY.map_eq
  have hJ_ne : J {p : Bool × Bool | p.2 ≠ p.1} = ENNReal.ofReal δ := by
    dsimp only [J]; rw [jointLaw_def, Measure.map_apply_of_aemeasurable hXY_ae
      (MeasurableSet.of_discrete (s := {p : Bool × Bool | p.2 ≠ p.1}))]; exact hne
  let a := (J {(false, false)}).toReal
  let b := (J {(false, true)}).toReal
  let c := (J {(true, false)}).toReal
  let d := (J {(true, true)}).toReal
  have hfin : ∀ p, J {p} ≠ ∞ := fun p ↦ measure_ne_top J {p}
  have hab : a + b = 1 / 2 := by
    have h1 : J {(false, false)} + J {(false, true)} = ENNReal.ofReal (1 / 2) := by
      rw [← measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
        ← show Prod.fst ⁻¹' ({false} : Set Bool) = {(false, false)} ∪ {(false, true)} by
          ext ⟨u, v⟩; cases u <;> cases v <;> simp,
        ← Measure.fst_apply (.singleton _), hJ_fst, berHalf_singleton]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (hfin _) (hfin _), ENNReal.toReal_ofReal (by norm_num)] at h2
  have hcd : c + d = 1 / 2 := by
    have h1 : J {(true, false)} + J {(true, true)} = ENNReal.ofReal (1 / 2) := by
      rw [← measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
        ← show Prod.fst ⁻¹' ({true} : Set Bool) = {(true, false)} ∪ {(true, true)} by
          ext ⟨u, v⟩; cases u <;> cases v <;> simp,
        ← Measure.fst_apply (.singleton _), hJ_fst, berHalf_singleton]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (hfin _) (hfin _), ENNReal.toReal_ofReal (by norm_num)] at h2
  have hac : a + c = 1 / 2 := by
    have h1 : J {(false, false)} + J {(true, false)} = ENNReal.ofReal (1 / 2) := by
      rw [← measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
        ← show Prod.snd ⁻¹' ({false} : Set Bool) = {(false, false)} ∪ {(true, false)} by
          ext ⟨u, v⟩; cases u <;> cases v <;> simp,
        ← Measure.snd_apply (.singleton _), hJ_snd, berHalf_singleton]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (hfin _) (hfin _), ENNReal.toReal_ofReal (by norm_num)] at h2
  have hbc : b + c = δ := by
    have h1 : J {(false, true)} + J {(true, false)} = ENNReal.ofReal δ := by
      rw [← measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _),
        ← show {p : Bool × Bool | p.2 ≠ p.1} = {(false, true)} ∪ {(true, false)} by
          ext ⟨u, v⟩; cases u <;> cases v <;> simp, hJ_ne]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (hfin _) (hfin _), ENNReal.toReal_ofReal hδ0] at h2
  refine measure_ext_of_singleton fun ⟨u, v⟩ ↦ ?_
  rw [← ENNReal.ofReal_toReal (hfin (u, v)), dsbsMeasure_singleton]
  cases u <;> cases v <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  · congr 1; dsimp [a] at *; linarith
  · congr 1; dsimp [b] at *; linarith
  · congr 1; dsimp [c] at *; linarith
  · congr 1; dsimp [d] at *; linarith

/-- **Example 1: Negative-order Sibson $\alpha$-mutual information of a doubly symmetric binary
source** (`conference_041818.tex:324-330`): for $0 < \delta < 1$ and $\alpha < 0$,
$$I_\alpha(\mathrm{dsbsMeasure}\,\delta) = -d_\alpha(\delta \Vert 1/2).$$ -/
theorem negSibsonMI_dsbsMeasure {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    negSibsonMI α (dsbsMeasure δ) = ENNReal.ofReal (-binaryRenyiDiv α δ (1 / 2)) := by
  have : IsProbabilityMeasure (dsbsMeasure δ) := isProbabilityMeasure_dsbsMeasure hδ0.le hδ1.le
  have h1m : 0 < 1 - δ := by linarith
  have h1α : 0 ≤ 1 - α := by linarith
  have hprod_ap : ∀ (Q : Measure Bool) (b₁ b₂ : Bool),
      (berHalf.prod Q) {(b₁, b₂)} = berHalf {b₁} * Q {b₂} := fun Q b₁ b₂ ↦ by
    rw [show ({(b₁, b₂)} : Set (Bool × Bool)) = {b₁} ×ˢ {b₂} by
      ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod]
  let C : ℝ := δ ^ α * (1 / 2 : ℝ) ^ (1 - α) + (1 - δ) ^ α * (1 / 2 : ℝ) ^ (1 - α)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hH_formula : ∀ (Q : Measure Bool) [IsProbabilityMeasure Q],
      negHellingerIntegral α (dsbsMeasure δ) ((dsbsMeasure δ).fst.prod Q) =
        ENNReal.ofReal ((((1 - δ) / 2) ^ α + (δ / 2) ^ α) * (1 / 2 : ℝ) ^ (1 - α) *
          ((Q {false}).toReal ^ (1 - α) + (1 - (Q {false}).toReal) ^ (1 - α))) := by
    intro Q hQ
    let q : ℝ := (Q {false}).toReal
    change negHellingerIntegral α (dsbsMeasure δ) ((dsbsMeasure δ).fst.prod Q) =
      ENNReal.ofReal ((((1 - δ) / 2) ^ α + (δ / 2) ^ α) * (1 / 2 : ℝ) ^ (1 - α) *
        (q ^ (1 - α) + (1 - q) ^ (1 - α)))
    have hq_nn : 0 ≤ q := ENNReal.toReal_nonneg
    have hsum : Q {false} + Q {true} = 1 := by
      rw [← measure_union (Set.disjoint_singleton.2 Bool.false_ne_true) (.singleton true),
        ← show (univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp, measure_univ]
    have hQf : Q {false} = ENNReal.ofReal q := (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
    have hQt : Q {true} = ENNReal.ofReal (1 - q) := by
      have h1q : (Q {true}).toReal = 1 - q := by
        have := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
          at this; linarith
      rw [← h1q, ENNReal.ofReal_toReal (measure_ne_top Q _)]
    have h1q_nn : 0 ≤ 1 - q := by
      simpa [q] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Q) (s := {false}))
    rw [fst_dsbsMeasure hδ0.le hδ1.le, negHellingerIntegral_fintype _ _ hα, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hprod_ap, dsbsMeasure_singleton, berHalf_singleton, hQf, hQt,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_rpow_of_pos (div_pos h1m zero_lt_two),
      ENNReal.ofReal_rpow_of_pos (div_pos hδ0 zero_lt_two),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) hq_nn) h1α,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) h1q_nn) h1α]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by norm_num) hq_nn, Real.mul_rpow (by norm_num) h1q_nn]; ring
  have hhalf_eq : (((1 - δ) / 2) ^ α + (δ / 2) ^ α) * (1 / 2 : ℝ) ^ (1 - α) *
      ((1 / 2 : ℝ) ^ (1 - α) + (1 / 2 : ℝ) ^ (1 - α)) = C := by
    have h2 : ∀ x : ℝ, 0 < x →
        (x / 2) ^ α * (1 / 2 : ℝ) ^ (1 - α) * (2 * (1 / 2 : ℝ) ^ (1 - α)) =
          x ^ α * (1 / 2 : ℝ) ^ (1 - α) := fun x hx ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow hx.le (by norm_num), one_div]
      have hpow : (2 : ℝ)⁻¹ ^ α * (2 : ℝ)⁻¹ ^ (1 - α) * (2 * (2 : ℝ)⁻¹ ^ (1 - α)) =
          (2 : ℝ)⁻¹ ^ (1 - α) := by
        have hinv_pow : (2 : ℝ)⁻¹ ^ α * (2 : ℝ)⁻¹ ^ (1 - α) = (2 : ℝ)⁻¹ := by
          rw [← Real.rpow_add (by norm_num), show α + (1 - α) = 1 by ring, Real.rpow_one]
        rw [← mul_assoc, hinv_pow]
        ring
      calc (x ^ α * (2 : ℝ)⁻¹ ^ α) * (2 : ℝ)⁻¹ ^ (1 - α) * (2 * (2 : ℝ)⁻¹ ^ (1 - α))
          = x ^ α * ((2 : ℝ)⁻¹ ^ α * (2 : ℝ)⁻¹ ^ (1 - α) * (2 * (2 : ℝ)⁻¹ ^ (1 - α))) := by ring
        _ = x ^ α * (2 : ℝ)⁻¹ ^ (1 - α) := by rw [hpow]
    dsimp only [C]
    calc (((1 - δ) / 2) ^ α + (δ / 2) ^ α) * (1 / 2 : ℝ) ^ (1 - α) *
          ((1 / 2 : ℝ) ^ (1 - α) + (1 / 2 : ℝ) ^ (1 - α))
        = ((1 - δ) / 2) ^ α * (1 / 2 : ℝ) ^ (1 - α) * (2 * (1 / 2 : ℝ) ^ (1 - α)) +
            (δ / 2) ^ α * (1 / 2 : ℝ) ^ (1 - α) * (2 * (1 / 2 : ℝ) ^ (1 - α)) := by ring
      _ = δ ^ α * (1 / 2 : ℝ) ^ (1 - α) + (1 - δ) ^ α * (1 / 2 : ℝ) ^ (1 - α) := by
        rw [h2 (1 - δ) h1m, h2 δ hδ0, add_comm]
  apply le_antisymm
  · refine (negSibsonMI_le_of_isProbabilityMeasure α (dsbsMeasure δ) berHalf).trans_eq ?_
    have hq_half : (berHalf {false}).toReal = 1 / 2 := by
      rw [berHalf_singleton, ENNReal.toReal_ofReal (by norm_num)]
    rw [negRenyiDiv_def, hH_formula berHalf, hq_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      hhalf_eq, ENNReal.log_ofReal_of_pos hC_pos, ← EReal.coe_mul, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, binaryRenyiDiv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  · rw [negSibsonMI_def]
    have hsup_le : sSup ((fun QY : Measure Bool ↦
        negRenyiDiv α (dsbsMeasure δ) ((dsbsMeasure δ).fst.prod QY)) ''
          {QY : Measure Bool | IsProbabilityMeasure QY}) ≤
        ((binaryRenyiDiv α δ (1 / 2) : ℝ) : EReal) := by
      refine sSup_le ?_; rintro _ ⟨QY, hQY, rfl⟩
      have : IsProbabilityMeasure QY := hQY
      let q : ℝ := (QY {false}).toReal
      have hq0 : q ∈ Ici (0 : ℝ) := ENNReal.toReal_nonneg
      have h1q0 : 1 - q ∈ Ici (0 : ℝ) := by
        change 0 ≤ 1 - q
        simpa [q] using ENNReal.toReal_mono ENNReal.one_ne_top
          (prob_le_one (μ := QY) (s := {false}))
      have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 - α)).2 hq0 h1q0
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) * q + (1 / 2 : ℝ) * (1 - q) = 1 / 2 := by ring
      simp only [smul_eq_mul] at hconv; rw [hmid] at hconv
      have hq_sum_ge : (1 / 2 : ℝ) ^ (1 - α) + (1 / 2 : ℝ) ^ (1 - α) ≤
          q ^ (1 - α) + (1 - q) ^ (1 - α) := by linarith
      have hH_ge : ENNReal.ofReal C ≤
          negHellingerIntegral α (dsbsMeasure δ) ((dsbsMeasure δ).fst.prod QY) := by
        rw [hH_formula QY, ← hhalf_eq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq_sum_ge (by positivity))
      dsimp only; rw [negRenyiDiv_def]
      refine (ereal_coe_mul_le_of_nonpos (inv_nonpos.2 (by linarith))
        (ENNReal.log_le_log_iff.2 hH_ge)).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos hC_pos, ← EReal.coe_mul, binaryRenyiDiv_def,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hneg_ge : ((-binaryRenyiDiv α δ (1 / 2) : ℝ) : EReal) ≤
        -sSup ((fun QY : Measure Bool ↦
          negRenyiDiv α (dsbsMeasure δ) ((dsbsMeasure δ).fst.prod QY)) ''
            {QY : Measure Bool | IsProbabilityMeasure QY}) := by
      have := EReal.neg_le_neg_iff.2 hsup_le; rwa [← EReal.coe_neg] at this
    exact (EReal.real_coe_toENNReal _).symm.trans_le (EReal.toENNReal_le_toENNReal hneg_ge)

/-- Symmetry of Example 1 under coordinate swap:
`negSibsonMI α ((dsbsMeasure δ).map Prod.swap) = ENNReal.ofReal (-binaryRenyiDiv α δ (1 / 2))`. -/
theorem negSibsonMI_dsbsMeasure_swap {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    negSibsonMI α ((dsbsMeasure δ).map Prod.swap) =
      ENNReal.ofReal (-binaryRenyiDiv α δ (1 / 2)) := by
  rw [map_swap_dsbsMeasure, negSibsonMI_dsbsMeasure hα hδ0 hδ1]

/-- **Random-variable form of Example 1** (`conference_041818.tex:325-330`): if
$X, Y \sim \mathrm{Ber}(1/2)$ with $\mathbb{P}(Y \ne X) = \delta \in (0, 1)$, then for every
$\alpha < 0$, $I_\alpha(X, Y) = -d_\alpha(\delta \Vert 1/2)$. -/
theorem rvNegSibsonMI_dsbs {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv Y_rv : Ω → Bool} (hX : HasLaw X_rv berHalf P) (hY : HasLaw Y_rv berHalf P)
    {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hne : P {ω | Y_rv ω ≠ X_rv ω} = ENNReal.ofReal δ) :
    rvNegSibsonMI α P X_rv Y_rv = ENNReal.ofReal (-binaryRenyiDiv α δ (1 / 2)) := by
  rw [rvNegSibsonMI_def, jointLaw_eq_dsbsMeasure hX hY hδ0.le hne,
    negSibsonMI_dsbsMeasure hα hδ0 hδ1]

/-- Symmetry $I_\alpha(X, Y) = I_\alpha(Y, X)$ for the doubly symmetric binary source
(`Example 1`, `conference_041818.tex:327`). -/
theorem rvNegSibsonMI_dsbs_comm {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv Y_rv : Ω → Bool} (hX : HasLaw X_rv berHalf P) (hY : HasLaw Y_rv berHalf P)
    {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hne : P {ω | Y_rv ω ≠ X_rv ω} = ENNReal.ofReal δ) :
    rvNegSibsonMI α P X_rv Y_rv = rvNegSibsonMI α P Y_rv X_rv := by
  have hne' : P {ω | X_rv ω ≠ Y_rv ω} = ENNReal.ofReal δ := by
    convert hne using 2; ext ω; exact ne_comm
  rw [rvNegSibsonMI_dsbs hX hY hα hδ0 hδ1 hne, rvNegSibsonMI_dsbs hY hX hα hδ0 hδ1 hne']

end Example1

/-! ### Example 2: Binary Erasure Channel
(, `conference_041818.tex:331-346`) -/

section Example2

/-- Canonical embedding of input bits `Bool` into `{0, 1, e}` modeled as `Fin 3` (`0` for `false`,
`1` for `true`, and `2` for erasure `e`). -/
def bitToFin3 (b : Bool) : Fin 3 := if b then 1 else 0

/-- Definitional unfolding of `bitToFin3`. -/
theorem bitToFin3_def (b : Bool) : bitToFin3 b = if b then 1 else 0 := (rfl)

@[simp] private lemma bitToFin3_false : bitToFin3 false = 0 := rfl
@[simp] private lemma bitToFin3_true : bitToFin3 true = 1 := rfl

/-- Binary erasure channel transition kernel $P_{Y \mid X = x}$ on `Bool` to `Fin 3` with erasure
probability $\delta$ (`Example 2`, `conference_041818.tex:333-340`). -/
noncomputable def becKernel (δ : ℝ) : Kernel Bool (Fin 3) where
  toFun b := ENNReal.ofReal (1 - δ) • Measure.dirac (bitToFin3 b) +
    ENNReal.ofReal δ • Measure.dirac 2
  measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦ measurable_of_countable _

/-- Definitional unfolding of `becKernel`. -/
@[simp, grind =]
theorem becKernel_apply (δ : ℝ) (b : Bool) :
    becKernel δ b = ENNReal.ofReal (1 - δ) • Measure.dirac (bitToFin3 b) +
      ENNReal.ofReal δ • Measure.dirac 2 := (rfl)

/-- Singleton transition probabilities of `becKernel δ` matching Equation (23)
(`conference_041818.tex:334-339`). -/
theorem becKernel_singleton (δ : ℝ) (b : Bool) (y : Fin 3) :
    becKernel δ b {y} =
      if y = bitToFin3 b then ENNReal.ofReal (1 - δ)
      else if y = 2 then ENNReal.ofReal δ else 0 := by
  cases b <;> fin_cases y <;> simp [becKernel_apply]

/-- For $0 \le \delta \le 1$, `becKernel δ` is a Markov kernel. -/
theorem isMarkovKernel_becKernel {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsMarkovKernel (becKernel δ) := ⟨fun b ↦ ⟨by
  simp only [becKernel_apply, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hδ0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- Joint distribution $\mathrm{Ber}(1/2) \otimes \mathrm{becKernel}(\delta)$ on `Bool × Fin 3`
for Example 2. -/
noncomputable def becJointMeasure (δ : ℝ) : Measure (Bool × Fin 3) :=
  berHalf ⊗ₘ becKernel δ

/-- Definitional unfolding of `becJointMeasure`. -/
theorem becJointMeasure_def (δ : ℝ) : becJointMeasure δ = berHalf ⊗ₘ becKernel δ := (rfl)

/-- For $0 \le \delta \le 1$, `becJointMeasure δ` is a probability measure. -/
theorem isProbabilityMeasure_becJointMeasure {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (becJointMeasure δ) := by
  let _ : IsMarkovKernel (becKernel δ) := isMarkovKernel_becKernel hδ0 hδ1
  rw [becJointMeasure_def]; infer_instance

/-- Singleton masses of `becJointMeasure δ` for $0 \le \delta \le 1$. -/
theorem becJointMeasure_singleton {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : Bool) (y : Fin 3) :
    becJointMeasure δ {(b, y)} = ENNReal.ofReal (1 / 2) * becKernel δ b {y} := by
  let _ : IsMarkovKernel (becKernel δ) := isMarkovKernel_becKernel hδ0 hδ1
  rw [becJointMeasure_def, compProd_singleton, berHalf_singleton]

/-- **Repaired Example 2 forward direction ($I_\alpha(X, Y)$ for $\alpha < 0$)**: for
$0 < \delta < 1$ and $\alpha < 0$, the exact negative-order Sibson $\alpha$-mutual information of
the binary erasure channel with $\mathrm{Ber}(1/2)$ input is
$$I_\alpha(X, Y) = -\frac{\alpha}{\alpha - 1}\log \delta$$
(attained uniquely at $Q_Y^\star = \delta_e$). -/
theorem negSibsonMI_becJointMeasure {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    negSibsonMI α (becJointMeasure δ) = ENNReal.ofReal (-(α / (α - 1)) * Real.log δ) := by
  let _ : IsMarkovKernel (becKernel δ) := isMarkovKernel_becKernel hδ0.le hδ1.le
  have : IsProbabilityMeasure (becJointMeasure δ) :=
    isProbabilityMeasure_becJointMeasure hδ0.le hδ1.le
  have hfst : (becJointMeasure δ).fst = berHalf := by
    rw [becJointMeasure_def, Measure.fst_compProd]
  have hprod_ap : ∀ (Q : Measure (Fin 3)) (b : Bool) (y : Fin 3),
      (berHalf.prod Q) {(b, y)} = ENNReal.ofReal (1 / 2) * Q {y} := fun Q b y ↦ by
    rw [show ({(b, y)} : Set (Bool × Fin 3)) = {b} ×ˢ {y} by
      ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod, berHalf_singleton]
  have hdiv_dirac :
      negRenyiDiv α (becJointMeasure δ) ((becJointMeasure δ).fst.prod (Measure.dirac 2)) =
        ((α / (α - 1) * Real.log δ : ℝ) : EReal) := by
    have hH : negHellingerIntegral α (becJointMeasure δ)
        ((becJointMeasure δ).fst.prod (Measure.dirac 2)) = ENNReal.ofReal (δ ^ α) := by
      rw [hfst, negHellingerIntegral_fintype _ _ hα, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.sum_univ_three, hprod_ap,
        becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton, bitToFin3_true,
        bitToFin3_false, Fin.reduceEq, ↓reduceIte,
        Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
      have hd0 : (Measure.dirac (2 : Fin 3)) {(0 : Fin 3)} = 0 := by simp
      have hd1 : (Measure.dirac (2 : Fin 3)) {(1 : Fin 3)} = 0 := by simp
      simp only [hd0, hd1, mul_zero,
        ENNReal.zero_rpow_of_pos (y := 1 - α) (by linarith), zero_add, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num) hδ0),
        ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num) hδ0.le]
      have hpow : (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) = 1 / 2 := by
        rw [← Real.rpow_add (by norm_num), show α + (1 - α) = 1 by ring, Real.rpow_one]
      calc (1 / 2 : ℝ) ^ α * δ ^ α * (1 / 2 : ℝ) ^ (1 - α) +
            (1 / 2 : ℝ) ^ α * δ ^ α * (1 / 2 : ℝ) ^ (1 - α)
          = 2 * ((1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α)) * δ ^ α := by ring
        _ = δ ^ α := by rw [hpow]; ring
    rw [negRenyiDiv_def, hH, ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hδ0 α),
      Real.log_rpow hδ0, ← EReal.coe_mul]
    congr 1; ring
  apply le_antisymm
  · refine (negSibsonMI_le_of_isProbabilityMeasure α (becJointMeasure δ)
      (Measure.dirac 2)).trans_eq ?_
    rw [hdiv_dirac, ← EReal.coe_neg, EReal.real_coe_toENNReal, ← neg_mul]
  · rw [negSibsonMI_def]
    have hsup_le : sSup ((fun QY : Measure (Fin 3) ↦
        negRenyiDiv α (becJointMeasure δ) ((becJointMeasure δ).fst.prod QY)) ''
          {QY : Measure (Fin 3) | IsProbabilityMeasure QY}) ≤
        ((α / (α - 1) * Real.log δ : ℝ) : EReal) := by
      refine sSup_le ?_; rintro _ ⟨QY, hQY, rfl⟩
      have : IsProbabilityMeasure QY := hQY
      dsimp only
      by_cases h0 : QY {0} = 0
      · by_cases h1 : QY {1} = 0
        · have hQ_eq : QY = Measure.dirac 2 := by
            have huniv : QY univ = 1 := measure_univ
            rw [show (univ : Set (Fin 3)) = {0} ∪ ({1} ∪ {2}) by ext y; fin_cases y <;> simp,
              measure_union (by simp) ((MeasurableSet.singleton 1).union (.singleton 2)),
              measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton 2),
              h0, h1, zero_add, zero_add] at huniv
            refine measure_ext_of_singleton fun y ↦ ?_
            fin_cases y <;> simp [h0, h1, huniv]
          rw [hQ_eq, hdiv_dirac]
        · rw [negRenyiDiv_eq_bot_of_not_ac (fun hac ↦ ?_) hα]
          · exact bot_le
          · have hzero : becJointMeasure δ {(false, 1)} = 0 := by
              rw [becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton]; simp
            have hpos : ((becJointMeasure δ).fst.prod QY) {(false, 1)} ≠ 0 := by
              rw [hfst, hprod_ap]
              exact mul_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne' h1
            exact hpos (hac hzero)
      · rw [negRenyiDiv_eq_bot_of_not_ac (fun hac ↦ ?_) hα]
        · exact bot_le
        · have hzero : becJointMeasure δ {(true, 0)} = 0 := by
            rw [becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton]; simp
          have hpos : ((becJointMeasure δ).fst.prod QY) {(true, 0)} ≠ 0 := by
            rw [hfst, hprod_ap]
            exact mul_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne' h0
          exact hpos (hac hzero)
    have hneg_ge : ((-(α / (α - 1)) * Real.log δ : ℝ) : EReal) ≤
        -sSup ((fun QY : Measure (Fin 3) ↦
          negRenyiDiv α (becJointMeasure δ) ((becJointMeasure δ).fst.prod QY)) ''
            {QY : Measure (Fin 3) | IsProbabilityMeasure QY}) := by
      have := EReal.neg_le_neg_iff.2 hsup_le; rwa [← EReal.coe_neg, ← neg_mul] at this
    exact (EReal.real_coe_toENNReal _).symm.trans_le (EReal.toENNReal_le_toENNReal hneg_ge)

/-- Base-$2$ bits phrasing of `negSibsonMI_becJointMeasure`:
`(negSibsonMI α (becJointMeasure δ)).toReal / Real.log 2 = -(α / (α - 1)) * Real.logb 2 δ`. -/
theorem toReal_negSibsonMI_becJointMeasure_div_log_two {α δ : ℝ} (hα : α < 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (negSibsonMI α (becJointMeasure δ)).toReal / Real.log 2 =
      -(α / (α - 1)) * Real.logb 2 δ := by
  have hc : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα (by linarith)
  have hnn : 0 ≤ -(α / (α - 1)) * Real.log δ :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hc.le) (Real.log_nonpos hδ0.le hδ1.le)
  rw [negSibsonMI_becJointMeasure hα hδ0 hδ1, ENNReal.toReal_ofReal hnn, mul_div_assoc,
    Real.log_div_log]

/-- **Repaired Example 2 reverse direction ($I_\alpha(Y, X) = \infty$ for $\alpha < 0$)**: for
$0 < \delta < 1$ and $\alpha < 0$, every candidate $Q_X$ on `Bool` violates
$P_Y \times Q_X \ll P_{YX}$, so $I_\alpha(Y, X) = \infty$. -/
theorem negSibsonMI_becJointMeasure_swap {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    negSibsonMI α ((becJointMeasure δ).map Prod.swap) = ∞ := by
  have : IsProbabilityMeasure (becJointMeasure δ) :=
    isProbabilityMeasure_becJointMeasure hδ0.le hδ1.le
  rw [negSibsonMI_def]
  have hsw : ∀ y b, (becJointMeasure δ).map Prod.swap {(y, b)} = becJointMeasure δ {(b, y)} :=
    fun y b ↦ by
      rw [Measure.map_apply measurable_swap (.singleton _),
        show Prod.swap ⁻¹' ({(y, b)} : Set (Fin 3 × Bool)) = {(b, y)} by
          ext ⟨u, v⟩; simp [Prod.ext_iff, and_comm]]
  have hS_bot : sSup ((fun QX : Measure Bool ↦
      negRenyiDiv α ((becJointMeasure δ).map Prod.swap)
        (((becJointMeasure δ).map Prod.swap).fst.prod QX)) ''
          {QX : Measure Bool | IsProbabilityMeasure QX}) = ⊥ := by
    refine sSup_eq_bot.2 fun z ⟨QX, hQX, hz⟩ ↦ ?_
    subst hz; have : IsProbabilityMeasure QX := hQX
    refine negRenyiDiv_eq_bot_of_not_ac (fun hac ↦ ?_) hα
    have hne : QX {false} ≠ 0 ∨ QX {true} ≠ 0 := by
      by_contra! hboth; have h1 : QX univ = 1 := measure_univ
      rw [show (univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
        measure_union (Set.disjoint_singleton.2 Bool.false_ne_true) (.singleton true),
        hboth.1, hboth.2, add_zero] at h1
      exact zero_ne_one h1
    have hpos_atom : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 - δ) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne'
        (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rcases hne with hf | ht
    · have hzero : (becJointMeasure δ).map Prod.swap {(1, false)} = 0 := by
        rw [hsw, becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton]; simp
      have h0 := hac hzero
      rw [show ({(1, false)} : Set (Fin 3 × Bool)) = {1} ×ˢ {false} by
        ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod] at h0
      refine mul_ne_zero (fun hz ↦ ?_) hf h0
      rw [Measure.fst_apply (.singleton _)] at hz
      have h1t : (becJointMeasure δ).map Prod.swap {(1, true)} =
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - δ) := by
        rw [hsw, becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton]; simp
      exact hpos_atom (h1t.symm.trans (measure_mono_null (by simp) hz))
    · have hzero : (becJointMeasure δ).map Prod.swap {(0, true)} = 0 := by
        rw [hsw, becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton]; simp
      have h0 := hac hzero
      rw [show ({(0, true)} : Set (Fin 3 × Bool)) = {0} ×ˢ {true} by
        ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod] at h0
      refine mul_ne_zero (fun hz ↦ ?_) ht h0
      rw [Measure.fst_apply (.singleton _)] at hz
      have h0f : (becJointMeasure δ).map Prod.swap {(0, false)} =
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - δ) := by
        rw [hsw, becJointMeasure_singleton hδ0.le hδ1.le, becKernel_singleton]; simp
      exact hpos_atom (h0f.symm.trans (measure_mono_null (by simp) hz))
  rw [hS_bot, EReal.neg_bot, EReal.toENNReal_top]

/-- **Asymmetry of negative-order Sibson $\alpha$-mutual information on the binary erasure
channel** (`Example 2`, , `conference_041818.tex:331-346`): for every
$0 < \delta < 1$ and $\alpha < 0$, $I_\alpha(X, Y) \ne I_\alpha(Y, X)$. -/
theorem negSibsonMI_becJointMeasure_ne_swap {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    negSibsonMI α (becJointMeasure δ) ≠ negSibsonMI α ((becJointMeasure δ).map Prod.swap) := by
  rw [negSibsonMI_becJointMeasure hα hδ0 hδ1, negSibsonMI_becJointMeasure_swap hα hδ0 hδ1]
  exact ENNReal.ofReal_lt_top.ne

/-- **Counterexample to unadjusted Equations (24)–(25) for $\alpha < 0$**: at $\delta = 1/2$ and
$\alpha = -1$, both unadjusted expressions in `conference_041818.tex:343-344` evaluate to strictly
negative real numbers (violating $I_\alpha \ge 0$), whereas the true value
`negSibsonMI (-1) (becJointMeasure (1 / 2))` equals $\frac{1}{2}\log 2 > 0$. -/
theorem bec_unadjusted_formula_neg_counterexample :
    -(((-1 : ℝ) / ((-1 : ℝ) - 1))) *
        Real.logb 2 ((1 / 2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ (((-1 : ℝ) - 1) / (-1 : ℝ))) < 0 ∧
      -(1 / ((-1 : ℝ) - 1)) *
        Real.logb 2 ((1 / 2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ ((-1 : ℝ) - 1)) < 0 ∧
      negSibsonMI (-1) (becJointMeasure (1 / 2)) = ENNReal.ofReal (2⁻¹ * Real.log 2) ∧
      0 < negSibsonMI (-1) (becJointMeasure (1 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have harg : (1 / 2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ (((-1 : ℝ) - 1) / (-1 : ℝ)) = 5 / 2 := by
      rw [show ((-1 : ℝ) - 1) / (-1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [harg, show -(((-1 : ℝ) / ((-1 : ℝ) - 1))) = -(1 / 2 : ℝ) by norm_num]
    exact mul_neg_of_neg_of_pos (by norm_num)
      (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
  · have harg : (1 / 2 : ℝ) + (1 - 1 / 2) * (2 : ℝ) ^ ((-1 : ℝ) - 1) = 5 / 8 := by
      rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]; norm_num
    rw [harg, show -(1 / ((-1 : ℝ) - 1)) = (1 / 2 : ℝ) by norm_num]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num))
        (Real.log_pos (by norm_num)))
  · rw [negSibsonMI_becJointMeasure (by norm_num) (by norm_num) (by norm_num)]
    congr 1; rw [one_div, Real.log_inv]; ring
  · rw [negSibsonMI_becJointMeasure (by norm_num) (by norm_num) (by norm_num)]
    rw [one_div, Real.log_inv]
    exact ENNReal.ofReal_pos.2 (by
      rw [show -((-1 : ℝ) / (-1 - 1)) * -Real.log 2 = 2⁻¹ * Real.log 2 by ring]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- **Positive-order ($\alpha > 0, \alpha \ne 1$) Verdú BEC formula for $I_\alpha(X, Y)$**
(explaining the positive-order origin of Equation (24), `conference_041818.tex:323,343`): for
$0 \le \delta \le 1$ and $\alpha > 0, \alpha \ne 1$,
$$I_\alpha(X, Y) = \frac{\alpha}{\alpha - 1}
  \log\left(\delta + (1 - \delta) 2^{\frac{\alpha - 1}{\alpha}}\right).$$ -/
theorem posSibsonMI_becJointMeasure {α δ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    posSibsonMI (ENNReal.ofReal α) (becJointMeasure δ) =
      ENNReal.ofReal (α / (α - 1) * Real.log (δ + (1 - δ) * (2 : ℝ) ^ ((α - 1) / α))) := by
  let _ : IsMarkovKernel (becKernel δ) := isMarkovKernel_becKernel hδ0 hδ1
  rw [becJointMeasure_def, posSibsonMI_compProd, sibsonMutualInfo_ofReal_eq _ _ hα0 hα1]
  congr 3
  rw [sibsonPartition_def, Fin.sum_univ_three]
  simp only [Fintype.sum_bool, berHalf_singleton, becKernel_singleton, bitToFin3_true,
    bitToFin3_false, Fin.reduceEq, ↓reduceIte,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (sub_nonneg.2 hδ1), ENNReal.toReal_ofReal hδ0, ENNReal.toReal_zero,
    Real.zero_rpow hα0.ne', mul_zero, add_zero, zero_add]
  have hterm0 : (1 / 2 * (1 - δ) ^ α) ^ α⁻¹ = (2 : ℝ) ^ (-α⁻¹) * (1 - δ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (sub_nonneg.2 hδ1) α),
      ← Real.rpow_mul (sub_nonneg.2 hδ1), mul_inv_cancel₀ hα0.ne', Real.rpow_one,
      one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have hterm2 : (1 / 2 * δ ^ α + 1 / 2 * δ ^ α) ^ α⁻¹ = δ := by
    rw [show 1 / 2 * δ ^ α + 1 / 2 * δ ^ α = δ ^ α by ring,
      ← Real.rpow_mul hδ0, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  rw [hterm0, hterm2]
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (-α⁻¹) = (2 : ℝ) ^ ((α - 1) / α) := by
    rw [← Real.rpow_one_add' (by norm_num) (by
      intro h; have : α⁻¹ = 1 := by linarith
      exact hα1 (inv_eq_one.1 this))]
    congr 1; field_simp [hα0.ne']; ring
  calc (2 : ℝ) ^ (-α⁻¹) * (1 - δ) + (2 : ℝ) ^ (-α⁻¹) * (1 - δ) + δ
      = δ + (1 - δ) * ((2 : ℝ) * (2 : ℝ) ^ (-α⁻¹)) := by ring
    _ = δ + (1 - δ) * (2 : ℝ) ^ ((α - 1) / α) := by rw [hpow2]

private noncomputable def becBackKernel : Kernel (Fin 3) Bool where
  toFun y := match y with | 0 => Measure.dirac false | 1 => Measure.dirac true | 2 => berHalf
  measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦ measurable_of_countable _

@[simp] private lemma becBackKernel_zero : becBackKernel 0 = Measure.dirac false := rfl
@[simp] private lemma becBackKernel_one : becBackKernel 1 = Measure.dirac true := rfl
@[simp] private lemma becBackKernel_two : becBackKernel 2 = berHalf := rfl

private instance isMarkovKernel_becBackKernel : IsMarkovKernel becBackKernel :=
  ⟨fun y ↦ by fin_cases y <;> dsimp [becBackKernel] <;> infer_instance⟩

/-- **Positive-order ($\alpha > 0, \alpha \ne 1$) Verdú BEC formula for $I_\alpha(Y, X)$**
(explaining the positive-order origin of Equation (25), `conference_041818.tex:323,344`): for
$0 \le \delta \le 1$ and $\alpha > 0, \alpha \ne 1$,
$$I_\alpha(Y, X) = \frac{1}{\alpha - 1}
  \log\left(\delta + (1 - \delta) 2^{\alpha - 1}\right).$$ -/
theorem posSibsonMI_becJointMeasure_swap {α δ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    posSibsonMI (ENNReal.ofReal α) ((becJointMeasure δ).map Prod.swap) =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (δ + (1 - δ) * (2 : ℝ) ^ (α - 1))) := by
  let _ : IsMarkovKernel (becKernel δ) := isMarkovKernel_becKernel hδ0 hδ1
  let PY : Measure (Fin 3) := becKernel δ ∘ₘ berHalf
  have hPY_sing : ∀ y : Fin 3, PY {y} =
      if y = 2 then ENNReal.ofReal δ else ENNReal.ofReal ((1 - δ) / 2) := fun y ↦ by
    dsimp only [PY]
    rw [Measure.bind_apply (.singleton y) (becKernel δ).aemeasurable, lintegral_fintype]
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
    rcases hy with rfl | rfl | rfl
    · simp only [Fintype.sum_bool, becKernel_singleton, berHalf_singleton, bitToFin3_true,
        bitToFin3_false, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add]
      rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    · simp only [Fintype.sum_bool, becKernel_singleton, berHalf_singleton, bitToFin3_true,
        bitToFin3_false, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero]
      rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    · simp only [Fintype.sum_bool, becKernel_singleton, berHalf_singleton, bitToFin3_true,
        bitToFin3_false, Fin.reduceEq, ↓reduceIte]
      rw [← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
  have hswap_eq : (becJointMeasure δ).map Prod.swap = PY ⊗ₘ becBackKernel := by
    refine measure_ext_of_singleton fun ⟨y, b⟩ ↦ ?_
    rw [Measure.map_apply measurable_swap (.singleton _),
      show Prod.swap ⁻¹' ({(y, b)} : Set (Fin 3 × Bool)) = {(b, y)} by
        ext ⟨u, v⟩; simp [Prod.ext_iff, and_comm],
      becJointMeasure_singleton hδ0 hδ1, compProd_singleton, hPY_sing, becKernel_singleton]
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
    rcases hy with rfl | rfl | rfl <;> cases b
    · simp only [bitToFin3_false, Fin.reduceEq, ↓reduceIte, becBackKernel_zero,
        Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    · have hd : (Measure.dirac false) ({true} : Set Bool) = 0 := by simp
      simp only [bitToFin3_true, Fin.reduceEq, ↓reduceIte, becBackKernel_zero, hd, mul_zero]
    · have hd : (Measure.dirac true) ({false} : Set Bool) = 0 := by simp
      simp only [bitToFin3_false, Fin.reduceEq, ↓reduceIte, becBackKernel_one, hd, mul_zero]
    · simp only [bitToFin3_true, Fin.reduceEq, ↓reduceIte, becBackKernel_one,
        Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    · simp only [bitToFin3_false, Fin.reduceEq, ↓reduceIte, becBackKernel_two, berHalf_singleton]
      exact mul_comm _ _
    · simp only [bitToFin3_true, Fin.reduceEq, ↓reduceIte, becBackKernel_two, berHalf_singleton]
      exact mul_comm _ _
  rw [hswap_eq, posSibsonMI_compProd, sibsonMutualInfo_ofReal_eq _ _ hα0 hα1]
  have hpart : sibsonPartition α PY becBackKernel =
      (δ + (1 - δ) * (2 : ℝ) ^ (α - 1)) ^ α⁻¹ := by
    rw [sibsonPartition_def]
    simp only [Fintype.sum_bool, Fin.sum_univ_three, hPY_sing, becBackKernel_zero,
      becBackKernel_one, becBackKernel_two, Fin.reduceEq, ↓reduceIte, berHalf_singleton]
    have hd_tt : (Measure.dirac true) ({true} : Set Bool) = 1 := by simp
    have hd_ff : (Measure.dirac false) ({false} : Set Bool) = 1 := by simp
    have hd_tf : (Measure.dirac false) ({true} : Set Bool) = 0 := by simp
    have hd_ft : (Measure.dirac true) ({false} : Set Bool) = 0 := by simp
    rw [hd_tt, hd_ff, hd_tf, hd_ft]
    simp only [ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 hδ1) zero_le_two),
      ENNReal.toReal_ofReal hδ0, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_one, ENNReal.toReal_zero, Real.one_rpow, Real.zero_rpow hα0.ne',
      mul_one, mul_zero, add_zero, zero_add]
    have hinner : (1 - δ) / 2 + δ * (1 / 2 : ℝ) ^ α =
        (2 : ℝ) ^ (-α) * (δ + (1 - δ) * (2 : ℝ) ^ (α - 1)) := by
      have h2a : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (α - 1) = (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num), show -α + (α - 1) = -1 by ring, Real.rpow_neg_one]; ring
      have h12 : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      rw [h12]
      calc (1 - δ) / 2 + δ * (2 : ℝ) ^ (-α)
          = δ * (2 : ℝ) ^ (-α) + (1 - δ) * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ (α - 1)) := by
            rw [h2a]; ring
        _ = (2 : ℝ) ^ (-α) * (δ + (1 - δ) * (2 : ℝ) ^ (α - 1)) := by ring
    have hpos_arg : 0 < δ + (1 - δ) * (2 : ℝ) ^ (α - 1) := by
      rcases eq_or_lt_of_le hδ0 with rfl | hpos
      · simp [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)]
      · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (sub_nonneg.2 hδ1) (by positivity))
    rw [hinner, Real.mul_rpow (by positivity) hpos_arg.le,
      ← Real.rpow_mul (by norm_num), neg_mul, mul_inv_cancel₀ hα0.ne', Real.rpow_neg_one]
    ring
  have hpos_arg : 0 < δ + (1 - δ) * (2 : ℝ) ^ (α - 1) := by
    rcases eq_or_lt_of_le hδ0 with rfl | hpos
    · simp [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)]
    · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (sub_nonneg.2 hδ1) (by positivity))
  rw [hpart, Real.log_rpow hpos_arg]
  congr 1; field_simp [hα0.ne', sub_ne_zero.2 hα1]

end Example2

/-! ### Example 3: Additive Gaussian Noise Channel (`conference_041818.tex:347-353`) -/

section Example3

variable {Ω : Type*} [MeasurableSpace Ω]

private def addShear (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.1 + p.2)

private lemma measurable_addShear : Measurable addShear :=
  measurable_fst.prodMk (measurable_fst.add measurable_snd)

private lemma measurable_gaussianPDF_pair (vN : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2) := by
  simp_rw [gaussianPDF_def, gaussianPDFReal]
  exact (measurable_const.mul
    ((((measurable_snd.sub measurable_fst).pow_const 2).neg.div_const _).exp)).ennreal_ofReal

private lemma measurable_gaussianPDF_left (vN : ℝ≥0) (y : ℝ) :
    Measurable (fun x : ℝ ↦ gaussianPDF x vN y) := by
  simp_rw [gaussianPDF_def, gaussianPDFReal]
  exact (measurable_const.mul
    ((((measurable_const.sub measurable_id).pow_const 2).neg.div_const _).exp)).ennreal_ofReal

private lemma jointLaw_gaussian_add_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv N_rv : Ω → ℝ} {vX vN : ℝ≥0}
    (hX : HasLaw X_rv (gaussianReal 0 vX) P) (hN : HasLaw N_rv (gaussianReal 0 vN) P)
    (hindep : IndepFun X_rv N_rv P) (hvN : vN ≠ 0) :
    jointLaw P X_rv (fun ω ↦ X_rv ω + N_rv ω) =
      ((gaussianReal 0 vX).prod volume).withDensity (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2) := by
  have hprod : P.map (fun ω ↦ (X_rv ω, N_rv ω)) =
      (gaussianReal 0 vX).prod (gaussianReal 0 vN) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable).1 hindep,
      hX.map_eq, hN.map_eq]
  have hjl : jointLaw P X_rv (fun ω ↦ X_rv ω + N_rv ω) =
      ((gaussianReal 0 vX).prod (gaussianReal 0 vN)).map addShear := by
    rw [jointLaw_def]
    have hcomp : (fun ω ↦ (X_rv ω, X_rv ω + N_rv ω)) = addShear ∘ (fun ω ↦ (X_rv ω, N_rv ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_addShear.aemeasurable
      (hX.aemeasurable.prodMk hN.aemeasurable), hprod]
  rw [hjl]
  have : IsProbabilityMeasure (((gaussianReal 0 vX).prod (gaussianReal 0 vN)).map addShear) :=
    ⟨by rw [Measure.map_apply measurable_addShear MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_addShear (hA.prod hB),
    Measure.prod_apply (measurable_addShear (hA.prod hB)),
    withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB),
    lintegral_prod _ ((measurable_gaussianPDF_pair vN).indicator (hA.prod hB)).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hpre : Prod.mk x ⁻¹' (addShear ⁻¹' (A ×ˢ B)) = (x + ·) ⁻¹' B := by
      ext n; simp [addShear, hx]
    have hind : ∀ y : ℝ, (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2) (x, y) =
        B.indicator (gaussianPDF x vN) y := fun y ↦ by
      by_cases hy : y ∈ B <;> simp [hx, hy]
    simp_rw [hind]
    rw [lintegral_indicator hB, ← gaussianReal_apply x hvN B, hpre,
      ← Measure.map_apply (measurable_const_add x) hB, gaussianReal_map_const_add, zero_add]
  · have hpre : Prod.mk x ⁻¹' (addShear ⁻¹' (A ×ˢ B)) = ∅ := by ext n; simp [addShear, hx]
    have hind : ∀ y : ℝ,
        (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2) (x, y) = 0 := fun y ↦ by
      simp [hx]
    simp_rw [hind]; rw [hpre, measure_empty, lintegral_zero]

private lemma fst_withDensity_gaussianPDF (vX : ℝ≥0) {vN : ℝ≥0} (hvN : vN ≠ 0) :
    (((gaussianReal 0 vX).prod volume).withDensity
      (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2)).fst = gaussianReal 0 vX := by
  have hm := measurable_gaussianPDF_pair vN
  ext A hA
  rw [Measure.fst_apply hA, withDensity_apply _ (measurable_fst hA),
    ← lintegral_indicator (measurable_fst hA),
    lintegral_prod _ (hm.indicator (measurable_fst hA)).aemeasurable, ← lintegral_indicator_one hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hind : ∀ y : ℝ,
        (Prod.fst ⁻¹' A).indicator (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2) (x, y) =
          gaussianPDF x vN y := fun y ↦ by simp [hx]
    simp_rw [hind]; simp [hx, lintegral_gaussianPDF_eq_one x hvN]
  · have hind : ∀ y : ℝ,
        (Prod.fst ⁻¹' A).indicator (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2) (x, y) = 0 := fun y ↦ by
      simp [hx]
    simp_rw [hind]; simp [hx]

private lemma isProbabilityMeasure_withDensity_gaussianPDF (vX : ℝ≥0) {vN : ℝ≥0} (hvN : vN ≠ 0) :
    IsProbabilityMeasure (((gaussianReal 0 vX).prod volume).withDensity
      (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2)) := ⟨by
  have h := congrArg (fun m : Measure ℝ ↦ m univ) (fst_withDensity_gaussianPDF vX hvN)
  rw [Measure.fst_apply MeasurableSet.univ, preimage_univ] at h
  exact h.trans measure_univ⟩

private lemma rpow_inv_rpow_of_neg' {α : ℝ} (hα : α < 0) (u : ℝ≥0∞) : (u ^ α⁻¹) ^ α = u := by
  have hinv : α⁻¹ < 0 := inv_lt_zero.2 hα
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [ENNReal.zero_rpow_of_neg hinv, ENNReal.top_rpow_of_neg hα]
  rcases eq_or_ne u ∞ with rfl | hutop
  · rw [ENNReal.top_rpow_of_neg hinv, ENNReal.zero_rpow_of_neg hα]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hα.ne, ENNReal.rpow_one]

private lemma div_rpow_mul_self_eq' {g q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {α : ℝ} (hα : α < 0) : (g / q) ^ α * q = g ^ α * q ^ (1 - α) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hqtop).symm
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [ENNReal.zero_div, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul hq0,
      ENNReal.top_mul (by
        rw [hq_eq, ENNReal.ofReal_rpow_of_pos hq_pos]
        exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hq_pos _)).ne')]
  rcases eq_or_ne g ∞ with rfl | hgtop
  · rw [ENNReal.top_div_of_lt_top hqtop.lt_top, ENNReal.top_rpow_of_neg hα, zero_mul, zero_mul]
  have hg_pos : 0 < g.toReal := ENNReal.toReal_pos hg0 hgtop
  rw [← ENNReal.ofReal_toReal hgtop, hq_eq, ← ENNReal.ofReal_div_of_pos hq_pos,
    ENNReal.ofReal_rpow_of_pos (div_pos hg_pos hq_pos),
    ENNReal.ofReal_rpow_of_pos hg_pos, ENNReal.ofReal_rpow_of_pos hq_pos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hg_pos.le hq_pos.le, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le, mul_assoc,
    ← Real.rpow_add_one hq_pos.ne', show -α + 1 = 1 - α by ring]

private lemma prod_withDensity_snd' (PX : Measure ℝ) [SigmaFinite PX]
    {u : ℝ → ℝ≥0∞} (hu : Measurable u) [IsFiniteMeasure (volume.withDensity u)] :
    (PX.prod volume).withDensity (fun p : ℝ × ℝ ↦ u p.2) = PX.prod (volume.withDensity u) := by
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB)]
  have hsplit : ∀ p : ℝ × ℝ, (A ×ˢ B).indicator (fun p' : ℝ × ℝ ↦ u p'.2) p =
      A.indicator 1 p.1 * B.indicator u p.2 := fun ⟨x, y⟩ ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  simp_rw [hsplit]
  rw [lintegral_prod_mul (measurable_one.indicator hA).aemeasurable (hu.indicator hB).aemeasurable,
    lintegral_indicator_one hA, lintegral_indicator hB, ← withDensity_apply _ hB]

private lemma negRenyiDiv_le_of_withDensity_prod {α : ℝ} (hα : α < 0)
    (vX : ℝ≥0) {vN : ℝ≥0} (hvN : vN ≠ 0) (QY : Measure ℝ) [IsProbabilityMeasure QY] :
    let PX := gaussianReal 0 vX
    let PXY := (PX.prod volume).withDensity (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2)
    let Z := ∫⁻ y, (∫⁻ x, gaussianPDF x vN y ^ α ∂PX) ^ α⁻¹
    negRenyiDiv α PXY (PX.prod QY) ≤ ((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z := by
  intro PX PXY Z
  have hf_meas := measurable_gaussianPDF_pair vN
  have hPXY_prob : IsProbabilityMeasure PXY := isProbabilityMeasure_withDensity_gaussianPDF vX hvN
  have hac : PXY ≪ PX.prod volume := withDensity_absolutelyContinuous _ _
  have hrn_PXY : PXY.rnDeriv (PX.prod volume) =ᵐ[PX.prod volume]
      fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2 := Measure.rnDeriv_withDensity _ hf_meas
  let g : ℝ → ℝ≥0∞ := fun y ↦ (∫⁻ x, gaussianPDF x vN y ^ α ∂PX) ^ α⁻¹
  have hg_meas : Measurable g := ((hf_meas.pow_const α).lintegral_prod_left).pow_const α⁻¹
  by_cases hqp : PX.prod QY ≪ PXY
  · have hqp_ρ : PX.prod QY ≪ PX.prod volume := hqp.trans hac
    have hQY_ρ : QY ≪ volume := Measure.AbsolutelyContinuous.mk fun B _ hρB ↦ by
      have h1 := hqp_ρ (by rw [Measure.prod_prod, hρB, mul_zero] : (PX.prod volume) (univ ×ˢ B) = 0)
      rwa [Measure.prod_prod, measure_univ, one_mul] at h1
    let q : ℝ → ℝ≥0∞ := QY.rnDeriv volume
    have hq_meas : Measurable q := Measure.measurable_rnDeriv QY volume
    have hQY_wd : volume.withDensity q = QY := Measure.withDensity_rnDeriv_eq QY volume hQY_ρ
    have : IsFiniteMeasure (volume.withDensity q) := by rw [hQY_wd]; infer_instance
    have hrn_prod : (PX.prod QY).rnDeriv (PX.prod volume) =ᵐ[PX.prod volume] fun p ↦ q p.2 := by
      rw [← hQY_wd, ← prod_withDensity_snd' PX hq_meas]
      exact Measure.rnDeriv_withDensity (PX.prod volume) (hq_meas.comp measurable_snd)
    have hH_eq : negHellingerIntegral α PXY (PX.prod QY) =
        ∫⁻ y, g y ^ α * q y ^ (1 - α) := by
      rw [negHellingerIntegral_eq_lintegral_rnDeriv_mul hac hqp_ρ hα]
      refine (lintegral_congr_ae
        (f := fun p ↦ PXY.rnDeriv (PX.prod volume) p ^ α *
          (PX.prod QY).rnDeriv (PX.prod volume) p ^ (1 - α))
        (g := fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2 ^ α * q p.2 ^ (1 - α))
        ((hrn_PXY.and hrn_prod).mono fun p ⟨hp1, hp2⟩ ↦ by
          dsimp only at hp1 hp2 ⊢; rw [hp1, hp2])).trans ?_
      rw [lintegral_prod_symm (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2 ^ α * q p.2 ^ (1 - α))
        ((hf_meas.pow_const α).mul ((hq_meas.comp measurable_snd).pow_const (1 - α))).aemeasurable]
      refine lintegral_congr fun y ↦ ?_; dsimp only
      rw [lintegral_mul_const _ (f := fun x ↦ gaussianPDF x vN y ^ α)
          ((measurable_gaussianPDF_left vN y).pow_const α),
        rpow_inv_rpow_of_neg' hα]
    have hZ_pow_le : Z ^ α ≤ negHellingerIntegral α PXY (PX.prod QY) := by
      rw [hH_eq]
      let S : Set ℝ := {y : ℝ | q y ≠ 0 ∧ q y ≠ ∞}
      have hS_meas : MeasurableSet S :=
        (hq_meas (measurableSet_singleton 0)).compl.inter
          (hq_meas (measurableSet_singleton ∞)).compl
      have hq_lt_top : ∀ᵐ y : ℝ, q y < ∞ := ae_lt_top hq_meas (by
        have := congrArg (fun m : Measure ℝ ↦ m univ) hQY_wd
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] at this
        exact (this.trans_lt ENNReal.one_lt_top).ne)
      have hS_ae_QY : ∀ᵐ y ∂QY, y ∈ S := by
        rw [← hQY_wd, ae_withDensity_iff hq_meas]
        exact hq_lt_top.mono fun y hy hq0 ↦ ⟨hq0, hy.ne⟩
      have hdiv_int : ∫⁻ y, g y / q y ∂QY ≤ Z := by
        rw [lintegral_congr_ae (hS_ae_QY.mono fun y hy ↦
            (indicator_of_mem hy (fun y' ↦ g y' / q y')).symm),
          ← hQY_wd, lintegral_withDensity_eq_lintegral_mul₀
            (g := S.indicator (fun y' ↦ g y' / q y')) hq_meas.aemeasurable
            ((hg_meas.div hq_meas).indicator hS_meas).aemeasurable]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ S
        · simp only [Pi.mul_apply, hy, indicator_of_mem]
          rw [mul_comm, ENNReal.div_mul_cancel hy.1 hy.2]
        · simp [hy]
      have hjensen : (∫⁻ y, g y / q y ∂QY) ^ α ≤ ∫⁻ y, (g y / q y) ^ α ∂QY := by
        have hj := lintegral_rpow_neg_le (IsProbabilityMeasure.ne_zero QY)
          (hg_meas.div hq_meas).aemeasurable hα
        rwa [measure_univ, ENNReal.one_rpow, one_mul] at hj
      have hrhs_le : ∫⁻ y, (g y / q y) ^ α ∂QY ≤ ∫⁻ y, g y ^ α * q y ^ (1 - α) := by
        rw [lintegral_congr_ae (hS_ae_QY.mono fun y hy ↦
            (indicator_of_mem hy (fun y' ↦ (g y' / q y') ^ α)).symm),
          ← hQY_wd, lintegral_withDensity_eq_lintegral_mul₀
            (g := S.indicator (fun y' ↦ (g y' / q y') ^ α)) hq_meas.aemeasurable
            (((hg_meas.div hq_meas).pow_const α).indicator hS_meas).aemeasurable]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ S
        · simp only [Pi.mul_apply, hy, indicator_of_mem]
          rw [mul_comm, div_rpow_mul_self_eq' hy.1 hy.2 hα]
        · simp [hy]
      exact (ENNReal.rpow_le_rpow_of_nonpos hdiv_int hα.le).trans (hjensen.trans hrhs_le)
    rw [negRenyiDiv_def]
    refine (ereal_coe_mul_le_of_nonpos (inv_nonpos.2 (by linarith))
      (ENNReal.log_le_log_iff.2 hZ_pow_le)).trans_eq ?_
    rw [ENNReal.log_rpow, ← mul_assoc, ← EReal.coe_mul,
      show (α - 1)⁻¹ * α = α / (α - 1) by ring]
  · rw [negRenyiDiv_eq_bot_of_not_ac hqp hα]; exact bot_le

private lemma gaussian_cond_rpow_lintegral {α : ℝ} (hα : α < 0)
    {vX vN : ℝ≥0} (hvX : vX ≠ 0) (hvN : vN ≠ 0)
    (hsub : -((vN : ℝ) / (vX : ℝ)) < α) (y : ℝ) :
    (∫⁻ x, gaussianPDF x vN y ^ α ∂(gaussianReal 0 vX)) ^ α⁻¹ =
      ENNReal.ofReal ((1 + α * ((vX : ℝ) / (vN : ℝ))) ^ ((α - 1) / (2 * α)) *
        gaussianPDFReal 0 (Real.toNNReal ((vN : ℝ) + α * (vX : ℝ))) y) := by
  have hvX' : 0 < (vX : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvX)
  have hvN' : 0 < (vN : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvN)
  let s : ℝ := (vN : ℝ) + α * (vX : ℝ)
  have hs : 0 < s := by
    have hsub' : -(vN : ℝ) / (vX : ℝ) < α := by rwa [neg_div]
    have := (div_lt_iff₀ hvX').1 hsub'
    dsimp [s]; linarith
  have hvS_coe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs.le
  have h2pi : 0 < 2 * Real.pi := by positivity
  let b : ℝ := s / (2 * (vX : ℝ) * (vN : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  let m : ℝ := α * (vX : ℝ) * y / s
  let c : ℝ := (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ *
    ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α * Real.exp (-(α * y ^ 2 / (2 * s)))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hpt : ∀ x : ℝ,
      gaussianPDF 0 vX x * gaussianPDF x vN y ^ α =
        ENNReal.ofReal (c * Real.exp (-b * (x - m) ^ 2)) := fun x ↦ by
    rw [gaussianPDF_def, gaussianPDF_def,
      ENNReal.ofReal_rpow_of_pos (gaussianPDFReal_pos x vN y hvN),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 vX x)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, sub_zero,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have hquad : -(x ^ 2) / (2 * (vX : ℝ)) + (-(y - x) ^ 2 / (2 * (vN : ℝ))) * α =
        -(α * y ^ 2 / (2 * s)) + (-b * (x - m) ^ 2) := by
      dsimp only [b, m]
      have hs_eq : (vN : ℝ) + α * (vX : ℝ) = s := rfl
      field_simp [hvX'.ne', hvN'.ne', hs.ne']
      linear_combination -(x ^ 2 * s - 2 * α * (vX : ℝ) * y * x + α * (vX : ℝ) * y ^ 2) * hs_eq
    calc (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (vX : ℝ))) *
          (((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α *
            Real.exp (-(y - x) ^ 2 / (2 * (vN : ℝ)) * α))
        = (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ *
            ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α *
            (Real.exp (-x ^ 2 / (2 * (vX : ℝ))) *
              Real.exp (-(y - x) ^ 2 / (2 * (vN : ℝ)) * α)) := by ring
      _ = c * Real.exp (-b * (x - m) ^ 2) := by
        rw [← Real.exp_add, hquad, Real.exp_add]; dsimp only [c]; ring
  have hint : Integrable (fun x : ℝ ↦ c * Real.exp (-b * (x - m) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right m).const_mul c
  have hmeas_pdf_x : Measurable (fun x : ℝ ↦ gaussianPDF x vN y ^ α) :=
    (measurable_gaussianPDF_left vN y).pow_const α
  have hint_val : ∫⁻ x, gaussianPDF x vN y ^ α ∂(gaussianReal 0 vX) =
      ENNReal.ofReal (c * Real.sqrt (Real.pi / b)) := by
    rw [gaussianReal_of_var_ne_zero 0 hvX,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 vX) hmeas_pdf_x]
    simp_rw [Pi.mul_apply, hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) m,
      integral_gaussian b]
  rw [hint_val, ENNReal.ofReal_rpow_of_pos (mul_pos hc_pos (Real.sqrt_pos.2 (by positivity)))]
  congr 1
  have hrad : Real.pi / b = 2 * Real.pi * (vX : ℝ) * ((vN : ℝ) / s) := by
    dsimp [b]; field_simp [hvX'.ne', hvN'.ne', hs.ne']
  have hsqrt : Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.pi * (vX : ℝ)) * Real.sqrt ((vN : ℝ) / s) := by
    rw [hrad, Real.sqrt_mul (by positivity)]
  have hc_simp : c * Real.sqrt (Real.pi / b) =
      ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α * ((vN : ℝ) / s) ^ (1 / 2 : ℝ) *
        Real.exp (-(α * y ^ 2 / (2 * s))) := by
    have hne : Real.sqrt (2 * Real.pi * (vX : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [hsqrt, Real.sqrt_eq_rpow ((vN : ℝ) / s)]; dsimp [c]
    calc (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ *
          ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α * Real.exp (-(α * y ^ 2 / (2 * s))) *
          (Real.sqrt (2 * Real.pi * (vX : ℝ)) * ((vN : ℝ) / s) ^ (1 / 2 : ℝ))
        = ((Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ * Real.sqrt (2 * Real.pi * (vX : ℝ))) *
            ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α * ((vN : ℝ) / s) ^ (1 / 2 : ℝ) *
            Real.exp (-(α * y ^ 2 / (2 * s))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]
  rw [hc_simp, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne, Real.rpow_one,
    ← Real.rpow_mul (div_nonneg hvN'.le hs.le), ← Real.exp_mul,
    show -(α * y ^ 2 / (2 * s)) * α⁻¹ = -y ^ 2 / (2 * s) by field_simp [hα.ne, hs.ne']]
  rw [gaussianPDFReal, hvS_coe, sub_zero]
  have hratio : s / (vN : ℝ) = 1 + α * ((vX : ℝ) / (vN : ℝ)) := by
    dsimp [s]; field_simp [hvN'.ne']
  have hpref : (Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹ * ((vN : ℝ) / s) ^ (1 / 2 * α⁻¹) =
      (s / (vN : ℝ)) ^ ((α - 1) / (2 * α)) * (Real.sqrt (2 * Real.pi * s))⁻¹ := by
    have h1 : (Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi * s))⁻¹ * (s / (vN : ℝ)) ^ (1 / 2 : ℝ) := by
      have hs_eq : Real.sqrt (2 * Real.pi * s) =
          Real.sqrt (2 * Real.pi * (vN : ℝ)) * (s / (vN : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [show 2 * Real.pi * s = (2 * Real.pi * (vN : ℝ)) * (s / (vN : ℝ)) by
              field_simp [hvN'.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (s / (vN : ℝ))]
      rw [hs_eq, mul_inv, mul_assoc ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹),
        inv_mul_cancel₀ (Real.rpow_pos_of_pos (div_pos hs hvN') _).ne', mul_one]
    have h2 : ((vN : ℝ) / s) ^ (1 / 2 * α⁻¹) = (s / (vN : ℝ)) ^ (-(1 / (2 * α))) := by
      rw [show (vN : ℝ) / s = (s / (vN : ℝ))⁻¹ by field_simp [hs.ne', hvN'.ne'],
        Real.inv_rpow (div_nonneg hs.le hvN'.le), ← Real.rpow_neg (div_nonneg hs.le hvN'.le)]
      congr 1; ring
    rw [h1, h2, mul_assoc, ← Real.rpow_add (div_pos hs hvN'),
      show (1 / 2 : ℝ) + -(1 / (2 * α)) = (α - 1) / (2 * α) by field_simp [hα.ne]; ring,
      mul_comm]
  rw [hpref, hratio, mul_assoc]

/-- **Example 3: Negative-order Sibson $\alpha$-mutual information of the additive Gaussian noise
channel** (`conference_041818.tex:347-351`): for independent $X \sim \mathcal{N}(0, \sigma_X^2)$
and $N \sim \mathcal{N}(0, \sigma_N^2)$ with $\sigma_X^2, \sigma_N^2 > 0$ and
$-\sigma_N^2 / \sigma_X^2 < \alpha < 0$,
$$I_\alpha(X, X + N) = -\frac{1}{2}\log\left(1 + \alpha \frac{\sigma_X^2}{\sigma_N^2}\right).$$ -/
theorem rvNegSibsonMI_gaussian_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv N_rv : Ω → ℝ} {vX vN : ℝ≥0} (hvX : vX ≠ 0) (hvN : vN ≠ 0)
    (hX : HasLaw X_rv (gaussianReal 0 vX) P) (hN : HasLaw N_rv (gaussianReal 0 vN) P)
    (hindep : IndepFun X_rv N_rv P)
    {α : ℝ} (hsub : -((vN : ℝ) / (vX : ℝ)) < α) (hα : α < 0) :
    rvNegSibsonMI α P X_rv (fun ω ↦ X_rv ω + N_rv ω) =
      ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 + α * ((vX : ℝ) / (vN : ℝ)))) := by
  have hvX' : 0 < (vX : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvX)
  have hvN' : 0 < (vN : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvN)
  let PX : Measure ℝ := gaussianReal 0 vX
  let PXY : Measure (ℝ × ℝ) :=
    (PX.prod volume).withDensity (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2)
  have hfst : PXY.fst = PX := fst_withDensity_gaussianPDF vX hvN
  have hPXY_prob : IsProbabilityMeasure PXY := isProbabilityMeasure_withDensity_gaussianPDF vX hvN
  rw [rvNegSibsonMI_def, jointLaw_gaussian_add_eq hX hN hindep hvN]
  change negSibsonMI α PXY = _
  let s : ℝ := (vN : ℝ) + α * (vX : ℝ)
  have hs : 0 < s := by
    have hsub' : -(vN : ℝ) / (vX : ℝ) < α := by rwa [neg_div]
    have := (div_lt_iff₀ hvX').1 hsub'
    dsimp [s]; linarith
  let vS : ℝ≥0 := Real.toNNReal s
  have hvS : vS ≠ 0 := by
    intro h0; have := congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) h0
    simp only [vS, Real.coe_toNNReal s hs.le, NNReal.coe_zero] at this; linarith
  let r : ℝ := 1 + α * ((vX : ℝ) / (vN : ℝ))
  have hr_pos : 0 < r := by
    have hsr : r = s / (vN : ℝ) := by dsimp [r, s]; field_simp [hvN'.ne']
    rw [hsr]; positivity
  let z_val : ℝ := r ^ ((α - 1) / (2 * α))
  have hz_pos : 0 < z_val := Real.rpow_pos_of_pos hr_pos _
  have hZ_eq : (∫⁻ y, (∫⁻ x, gaussianPDF x vN y ^ α ∂PX) ^ α⁻¹) = ENNReal.ofReal z_val := by
    dsimp only [PX]
    simp_rw [gaussian_cond_rpow_lintegral hα hvX hvN hsub]
    change (∫⁻ y, ENNReal.ofReal (z_val * gaussianPDFReal 0 vS y)) = ENNReal.ofReal z_val
    simp_rw [ENNReal.ofReal_mul hz_pos.le]
    rw [lintegral_const_mul _ (measurable_gaussianPDFReal 0 vS).ennreal_ofReal,
      lintegral_gaussianPDFReal_eq_one 0 hvS, mul_one]
  have hdiv_val : ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal z_val) =
      (((1 / 2 : ℝ) * Real.log r : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos hz_pos, ← EReal.coe_mul]
    congr 1; dsimp [z_val]
    rw [Real.log_rpow hr_pos]
    have hα1 : α - 1 ≠ 0 := by linarith
    field_simp [hα.ne, hα1]
  apply le_antisymm
  · refine (negSibsonMI_le_of_isProbabilityMeasure α PXY (gaussianReal 0 vS)).trans_eq ?_
    rw [hfst]
    have hf_meas := measurable_gaussianPDF_pair vN
    have hac : PXY ≪ PX.prod volume := withDensity_absolutelyContinuous _ _
    have hrn_PXY : PXY.rnDeriv (PX.prod volume) =ᵐ[PX.prod volume]
        fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2 := Measure.rnDeriv_withDensity _ hf_meas
    have hqp_star : PX.prod (gaussianReal 0 vS) ≪ PXY :=
      Measure.AbsolutelyContinuous.mk fun E hE hPE ↦ by
        rw [withDensity_apply _ hE, ← lintegral_indicator hE,
          lintegral_eq_zero_iff (hf_meas.indicator hE)] at hPE
        have hnull : (PX.prod volume) E = 0 :=
          measure_eq_zero_iff_ae_notMem.2 (hPE.mono fun p hp hpE ↦ by
            rw [indicator_of_mem hpE] at hp
            exact (gaussianPDF_pos p.1 hvN p.2).ne' hp)
        exact (Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.rfl)
          (gaussianReal_absolutelyContinuous 0 hvS)) hnull
    have : IsFiniteMeasure (volume.withDensity (gaussianPDF 0 vS)) := by
      rw [← gaussianReal_of_var_ne_zero 0 hvS]; infer_instance
    have hrn_star : (PX.prod (gaussianReal 0 vS)).rnDeriv (PX.prod volume) =ᵐ[PX.prod volume]
        fun p ↦ gaussianPDF 0 vS p.2 := by
      rw [gaussianReal_of_var_ne_zero 0 hvS,
        ← prod_withDensity_snd' PX (measurable_gaussianPDF 0 vS)]
      exact Measure.rnDeriv_withDensity _ ((measurable_gaussianPDF 0 vS).comp measurable_snd)
    have hH_star : negHellingerIntegral α PXY (PX.prod (gaussianReal 0 vS)) =
        ENNReal.ofReal (z_val ^ α) := by
      rw [negHellingerIntegral_eq_lintegral_rnDeriv_mul hac (hqp_star.trans hac) hα]
      refine (lintegral_congr_ae
        (f := fun p ↦ PXY.rnDeriv (PX.prod volume) p ^ α *
          (PX.prod (gaussianReal 0 vS)).rnDeriv (PX.prod volume) p ^ (1 - α))
        (g := fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2 ^ α * gaussianPDF 0 vS p.2 ^ (1 - α))
        ((hrn_PXY.and hrn_star).mono fun p ⟨hp1, hp2⟩ ↦ by
          dsimp only at hp1 hp2 ⊢; rw [hp1, hp2])).trans ?_
      rw [lintegral_prod_symm
        (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2 ^ α * gaussianPDF 0 vS p.2 ^ (1 - α))
        ((hf_meas.pow_const α).mul
          (((measurable_gaussianPDF 0 vS).comp measurable_snd).pow_const (1 - α))).aemeasurable]
      have hpt_y : ∀ y : ℝ,
          (∫⁻ x, gaussianPDF x vN y ^ α * gaussianPDF 0 vS y ^ (1 - α) ∂PX) =
            ENNReal.ofReal (z_val ^ α * gaussianPDFReal 0 vS y) := fun y ↦ by
        rw [lintegral_mul_const _ (f := fun x ↦ gaussianPDF x vN y ^ α)
          ((measurable_gaussianPDF_left vN y).pow_const α)]
        have hg_pow : ∫⁻ x, gaussianPDF x vN y ^ α ∂PX =
            ENNReal.ofReal ((z_val * gaussianPDFReal 0 vS y) ^ α) := by
          dsimp only [PX]
          rw [← rpow_inv_rpow_of_neg' hα (∫⁻ x, gaussianPDF x vN y ^ α ∂(gaussianReal 0 vX)),
            gaussian_cond_rpow_lintegral hα hvX hvN hsub y,
            ENNReal.ofReal_rpow_of_pos (mul_pos hz_pos (gaussianPDFReal_pos 0 vS y hvS))]
        rw [hg_pow, gaussianPDF_def,
          ENNReal.ofReal_rpow_of_pos (gaussianPDFReal_pos 0 vS y hvS),
          ← ENNReal.ofReal_mul
            (Real.rpow_nonneg (mul_nonneg hz_pos.le (gaussianPDFReal_nonneg 0 vS y)) α)]
        congr 1
        have hp_pos : 0 < gaussianPDFReal 0 vS y := gaussianPDFReal_pos 0 vS y hvS
        rw [Real.mul_rpow hz_pos.le hp_pos.le, mul_assoc, ← Real.rpow_add hp_pos,
          show α + (1 - α) = 1 by ring, Real.rpow_one]
      simp_rw [hpt_y, ENNReal.ofReal_mul (Real.rpow_pos_of_pos hz_pos α).le]
      rw [lintegral_const_mul _ (measurable_gaussianPDFReal 0 vS).ennreal_ofReal,
        lintegral_gaussianPDFReal_eq_one 0 hvS, mul_one]
    rw [negRenyiDiv_def, hH_star,
      ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hz_pos α), Real.log_rpow hz_pos,
      ← EReal.coe_mul, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    congr 1
    change -((α - 1)⁻¹ * (α * Real.log (r ^ ((α - 1) / (2 * α))))) = -(1 / 2 : ℝ) * Real.log r
    rw [Real.log_rpow hr_pos]
    have hα1 : α - 1 ≠ 0 := by linarith
    field_simp [hα.ne, hα1]
  · rw [negSibsonMI_def, hfst]
    have hsup_le : sSup ((fun QY : Measure ℝ ↦ negRenyiDiv α PXY (PX.prod QY)) ''
        {QY : Measure ℝ | IsProbabilityMeasure QY}) ≤
        (((1 / 2 : ℝ) * Real.log r : ℝ) : EReal) := by
      refine sSup_le ?_; rintro _ ⟨QY, hQY, rfl⟩
      have : IsProbabilityMeasure QY := hQY
      exact (negRenyiDiv_le_of_withDensity_prod hα vX hvN QY).trans_eq (by rw [hZ_eq, hdiv_val])
    have hneg_ge : ((-(1 / 2 : ℝ) * Real.log r : ℝ) : EReal) ≤
        -sSup ((fun QY : Measure ℝ ↦ negRenyiDiv α PXY (PX.prod QY)) ''
          {QY : Measure ℝ | IsProbabilityMeasure QY}) := by
      have := EReal.neg_le_neg_iff.2 hsup_le; rwa [← EReal.coe_neg, ← neg_mul] at this
    exact (EReal.real_coe_toENNReal _).symm.trans_le (EReal.toENNReal_le_toENNReal hneg_ge)

/-- **Phase transition of Example 3 at or beyond the critical variance threshold**
(`conference_041818.tex:352`): when $\alpha \le -\sigma_N^2 / \sigma_X^2$, completing the square
fails and $I_\alpha(X, X + N) = \infty$. -/
theorem rvNegSibsonMI_gaussian_add_of_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv N_rv : Ω → ℝ} {vX vN : ℝ≥0} (hvX : vX ≠ 0) (hvN : vN ≠ 0)
    (hX : HasLaw X_rv (gaussianReal 0 vX) P) (hN : HasLaw N_rv (gaussianReal 0 vN) P)
    (hindep : IndepFun X_rv N_rv P)
    {α : ℝ} (hle : α ≤ -((vN : ℝ) / (vX : ℝ))) :
    rvNegSibsonMI α P X_rv (fun ω ↦ X_rv ω + N_rv ω) = ∞ := by
  have hvX' : 0 < (vX : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvX)
  have hvN' : 0 < (vN : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvN)
  have hα : α < 0 := hle.trans_lt (neg_lt_zero.2 (div_pos hvN' hvX'))
  have hinv_neg : α⁻¹ < 0 := inv_lt_zero.2 hα
  let PX : Measure ℝ := gaussianReal 0 vX
  let PXY : Measure (ℝ × ℝ) :=
    (PX.prod volume).withDensity (fun p : ℝ × ℝ ↦ gaussianPDF p.1 vN p.2)
  have hfst : PXY.fst = PX := fst_withDensity_gaussianPDF vX hvN
  rw [rvNegSibsonMI_def, jointLaw_gaussian_add_eq hX hN hindep hvN, negSibsonMI_def]
  change (-(sSup ((fun QY : Measure ℝ ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
    {QY : Measure ℝ | IsProbabilityMeasure QY}))).toENNReal = ∞
  rw [hfst]
  have hs_np : (vN : ℝ) + α * (vX : ℝ) ≤ 0 := by
    have hle' : α ≤ -(vN : ℝ) / (vX : ℝ) := by rwa [neg_div]
    have := (le_div_iff₀ hvX').1 hle'
    linarith
  have hcond_top : ∀ y : ℝ, ∫⁻ x, gaussianPDF x vN y ^ α ∂PX = ∞ := fun y ↦ by
    have hmeas_pdf_x : Measurable (fun x : ℝ ↦ gaussianPDF x vN y ^ α) :=
      (measurable_gaussianPDF_left vN y).pow_const α
    rw [show PX = gaussianReal 0 vX from rfl, gaussianReal_of_var_ne_zero 0 hvX,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 vX) hmeas_pdf_x,
      ← top_le_iff]
    let A : ℝ := -(((vN : ℝ) + α * (vX : ℝ)) / (2 * (vX : ℝ) * (vN : ℝ)))
    let B : ℝ := α * y / (vN : ℝ)
    let D : ℝ := -(α * y ^ 2 / (2 * (vN : ℝ)))
    have hA : 0 ≤ A := neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hs_np (by positivity))
    let c₀ : ℝ := (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ *
      ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α * Real.exp D
    have hc₀_ne : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by dsimp [c₀]; positivity)).ne'
    have hpt : ∀ x : ℝ, (gaussianPDF 0 vX * fun x' ↦ gaussianPDF x' vN y ^ α) x =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ *
          ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α *
          Real.exp (A * x ^ 2 + B * x + D)) := fun x ↦ by
      simp only [Pi.mul_apply, gaussianPDF_def,
        ENNReal.ofReal_rpow_of_pos (gaussianPDFReal_pos x vN y hvN),
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 vX x)]
      congr 1
      rw [gaussianPDFReal, gaussianPDFReal, sub_zero,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      have hq : -x ^ 2 / (2 * (vX : ℝ)) + (-(y - x) ^ 2 / (2 * (vN : ℝ))) * α =
          A * x ^ 2 + B * x + D := by dsimp [A, B, D]; field_simp [hvX'.ne', hvN'.ne']; ring
      calc (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (vX : ℝ))) *
            (((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α *
              Real.exp (-(y - x) ^ 2 / (2 * (vN : ℝ)) * α))
          = (Real.sqrt (2 * Real.pi * (vX : ℝ)))⁻¹ *
              ((Real.sqrt (2 * Real.pi * (vN : ℝ)))⁻¹) ^ α *
              (Real.exp (-x ^ 2 / (2 * (vX : ℝ))) *
                Real.exp (-(y - x) ^ 2 / (2 * (vN : ℝ)) * α)) := by ring
        _ = _ := by rw [← Real.exp_add, hq]
    rcases le_or_gt 0 B with hB | hB
    · calc (∞ : ℝ≥0∞) = ENNReal.ofReal c₀ * volume (Ici (0 : ℝ)) := by
            rw [Real.volume_Ici, ENNReal.mul_top hc₀_ne]
        _ = ∫⁻ _ in Ici (0 : ℝ), ENNReal.ofReal c₀ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ici (0 : ℝ), (gaussianPDF 0 vX * fun x' ↦ gaussianPDF x' vN y ^ α) x := by
          refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_
          rw [hpt x]; refine ENNReal.ofReal_le_ofReal ?_
          have hx0 : 0 ≤ x := hx
          have hle_exp : D ≤ A * x ^ 2 + B * x + D := by
            have : 0 ≤ A * x ^ 2 + B * x :=
              add_nonneg (mul_nonneg hA (sq_nonneg x)) (mul_nonneg hB hx0)
            linarith
          dsimp [c₀]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle_exp) (by positivity)
        _ ≤ _ := setLIntegral_le_lintegral _ _
    · calc (∞ : ℝ≥0∞) = ENNReal.ofReal c₀ * volume (Iic (0 : ℝ)) := by
            rw [Real.volume_Iic, ENNReal.mul_top hc₀_ne]
        _ = ∫⁻ _ in Iic (0 : ℝ), ENNReal.ofReal c₀ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Iic (0 : ℝ), (gaussianPDF 0 vX * fun x' ↦ gaussianPDF x' vN y ^ α) x := by
          refine setLIntegral_mono' measurableSet_Iic fun x hx ↦ ?_
          rw [hpt x]; refine ENNReal.ofReal_le_ofReal ?_
          have hx0 : x ≤ 0 := hx
          have hle_exp : D ≤ A * x ^ 2 + B * x + D := by
            have : 0 ≤ A * x ^ 2 + B * x :=
              add_nonneg (mul_nonneg hA (sq_nonneg x)) (mul_nonneg_of_nonpos_of_nonpos hB.le hx0)
            linarith
          dsimp [c₀]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle_exp) (by positivity)
        _ ≤ _ := setLIntegral_le_lintegral _ _
  have hZ0 : (∫⁻ y, (∫⁻ x, gaussianPDF x vN y ^ α ∂PX) ^ α⁻¹) = 0 := by
    simp_rw [hcond_top, ENNReal.top_rpow_of_neg hinv_neg, lintegral_zero]
  have hS_bot : sSup ((fun QY : Measure ℝ ↦ negRenyiDiv α PXY (PX.prod QY)) ''
      {QY : Measure ℝ | IsProbabilityMeasure QY}) = ⊥ := by
    refine sSup_eq_bot.2 fun z ⟨QY, hQY, hz⟩ ↦ ?_
    subst hz; have : IsProbabilityMeasure QY := hQY
    refine eq_bot_iff.2 ((negRenyiDiv_le_of_withDensity_prod hα vX hvN QY).trans_eq ?_)
    rw [hZ0, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (div_pos_of_neg_of_neg hα (by linarith))]
  rw [hS_bot, EReal.neg_bot, EReal.toENNReal_top]

end Example3

end Papers.arxiv_2202_03951
