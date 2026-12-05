module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v1),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Probability.LargeDeviations.Basic

import TauCeti.Data.EReal.Operations

/-!
# Maxitive Integration, Concentrations, Duality Bounds, and Minimal Rate Functions

This module formalizes Section 2 (*Preliminaries on maxitive integration*) of José M. Zapata,
*"On the representation of weakly maxitive monetary risk measures and their rate functions"*
(`arXiv:2207.05982v1`):

1. **Borel extended-real function space `BorelBotFun E`** ($B(E)$): bundled measurable functions
   $f \colon E \to \mathbb{R} \cup \{-\infty\}$ (`f x ≠ ⊤`) with lattice, truncation, positive
   scaling ($-\infty \cdot 0 = 0$), convex-combination, and indicator operations, plus subclasses
   $L(E)$, $U(E)$, $C(E)$, $\bar{B}(E)$, and $\bar{C}(E)$.
2. **Concentrations**: `IsConcentration`, `IsMaxitiveConcentration`,
   `IsWeaklyMaxitiveConcentration`, and `IsTightConcentration`.
3. **Cattaneo convex integral**: `convexIntegral` ($\phi_J(f) = \sup_{c \in \mathbb{R}} \{c +
   J_{\{f > c\}}\}$), `erealUpperAdd`, and properties `(b1)`–`(b7)`.
4. **Duality bounds, minimal rate function, neighborhood representation, and Bryc's proposition**:
   `duality_lower_iff`, `duality_upper_iff`, `minRateFunction` ($I_{\min}$), minimality and lower
   semicontinuity, $-I_{\min}(x) = \inf_{U \in \mathcal{U}_x} J_U$, and the four-bound Bryc
   proposition together with goodness of $I_{\min}$ on Hausdorff spaces.

## Main declarations

- `Papers.arxiv_2207_05982.BorelBotFun` and its constructors/subclasses (`const`, `addConst`,
  `posSMul`, `convexComb`, `ofMeasurableReal`, `ofContinuousMap`, `ofLSC`, `ofUSC`,
  `complIndicatorBot`, `indicatorBot`, `constIndicatorBot`, `minConst`, `maxConst`, `IsLSC`,
  `IsUSC`, `IsCont`, `IsBoundedAbove`, `IsBoundedAboveCont`).
- `Papers.arxiv_2207_05982.IsConcentration`, `Papers.arxiv_2207_05982.IsMaxitiveConcentration`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveConcentration`,
  `Papers.arxiv_2207_05982.IsTightConcentration`.
- `Papers.arxiv_2207_05982.convexIntegral`, `Papers.arxiv_2207_05982.erealUpperAdd`, and
  `(b1)`–`(b7)`.
- `Papers.arxiv_2207_05982.duality_lower_iff`, `Papers.arxiv_2207_05982.duality_upper_iff`,
  `Papers.arxiv_2207_05982.minRateFunction`,
  `Papers.arxiv_2207_05982.isLeast_minRateFunction_lowerLDP`,
  `Papers.arxiv_2207_05982.isLeast_minRateFunction_lowerLP`,
  `Papers.arxiv_2207_05982.neg_coe_minRateFunction_eq_biInf_basis`,
  `Papers.arxiv_2207_05982.minRateFunction_bounds_of_tight_weaklyMaxitive`,
  `Papers.arxiv_2207_05982.isGoodRateFunction_minRateFunction`.

## Source correspondence

- Section 2 (`\label{sec:preliminaries}`, lines 299–335 of `submissionJMAA.tex`):
  `BorelBotFun`, `IsConcentration`, `IsMaxitiveConcentration`, `convexIntegral`
  (`\eqref{eq:maxitiveInt}`), `convexIntegral_eq_iSup_ge` (Footnote 6), and `(b1)`–`(b7)`.
- Section 2, Theorem `\label{thm:dualityBounds}` (`\eqref{eq:LowerLDP}`–`\eqref{eq:UpperLP}`,
  lines 338–357): `duality_lower_iff`, `duality_upper_iff`.
- Section 2, `\eqref{eq:minRate}`, Propositions `\label{prop:lowerBounds}` and
  `\label{prop:representationRate}` (lines 360–379): `minRateFunction`,
  `lowerSemicontinuous_minRateFunction`, `isLeast_minRateFunction_lowerLDP`,
  `isLeast_minRateFunction_lowerLP`, `neg_coe_minRateFunction_eq_biInf_basis`,
  `neg_coe_minRateFunction_eq_biInf_isOpen`.
- Section 2, Weak maxitivity, Definition `\label{def:tightness}`, and Proposition
  `\label{prop:Bryc}` (lines 381–421): `IsWeaklyMaxitiveConcentration`,
  `IsMaxitiveConcentration.isWeaklyMaxitiveConcentration`, `IsTightConcentration`,
  `minRateFunction_bounds_of_tight_weaklyMaxitive`, `isGoodRateFunction_minRateFunction`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_05982

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Bundled Borel Extended-Real Function Space `BorelBotFun E` ($B(E)$) -/

/-- The space $B(E)$ of Borel measurable functions $f \colon E \to \mathbb{R} \cup \{-\infty\}$,
modeled as measurable maps `E → EReal` satisfying `∀ x, f x ≠ ⊤`. -/
@[ext]
structure BorelBotFun (E : Type*) [MeasurableSpace E] where
  /-- Underlying extended-real function `E → EReal`. -/
  toFun : E → EReal
  /-- Measurability of `toFun`. -/
  measurable' : Measurable toFun
  /-- Exclusion of `+∞`: `toFun` never attains `⊤`. -/
  ne_top' : ∀ x, toFun x ≠ ⊤

namespace BorelBotFun

section Basic

variable {E : Type*} [MeasurableSpace E]

/-- Coercion of a bundled function in `BorelBotFun E` to an ordinary map `E → EReal`. -/
instance instFunLike : FunLike (BorelBotFun E) E EReal where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : BorelBotFun E) : f.toFun = ⇑f := by rfl
@[simp, grind =] theorem coe_mk (f : E → EReal) (hf : Measurable f) (ht : ∀ x, f x ≠ ⊤) :
    ⇑(⟨f, hf, ht⟩ : BorelBotFun E) = f := by rfl

/-- Pointwise extensionality for `BorelBotFun E`. -/
@[ext] theorem ext_iff_apply {f g : BorelBotFun E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
/-- Every `f : BorelBotFun E` is measurable as a function `E → EReal`. -/
@[fun_prop] protected theorem measurable (f : BorelBotFun E) : Measurable (f : E → EReal) :=
  f.measurable'
@[simp] theorem apply_ne_top (f : BorelBotFun E) (x : E) : f x ≠ ⊤ := f.ne_top' x
/-- Every `f : BorelBotFun E` is pointwise strictly below `⊤`. -/
theorem apply_lt_top (f : BorelBotFun E) (x : E) : f x < ⊤ := lt_top_iff_ne_top.2 (f.ne_top' x)
/-- Strict superlevel sets `{x | a < f x}` of `f : BorelBotFun E` are measurable. -/
theorem measurableSet_gt (f : BorelBotFun E) (a : EReal) : MeasurableSet {x | a < f x} :=
  _root_.measurableSet_lt measurable_const f.measurable
/-- Non-strict superlevel sets `{x | a ≤ f x}` of `f : BorelBotFun E` are measurable. -/
theorem measurableSet_ge (f : BorelBotFun E) (a : EReal) : MeasurableSet {x | a ≤ f x} :=
  _root_.measurableSet_le measurable_const f.measurable

/-- Pointwise partial order `f ≤ g ↔ ∀ x, f x ≤ g x` on `BorelBotFun E`. -/
instance instPartialOrder : PartialOrder (BorelBotFun E) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective
theorem le_def {f g : BorelBotFun E} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- The constant `⊥` (`-∞`) function is the bottom element of `BorelBotFun E`. -/
instance instOrderBot : OrderBot (BorelBotFun E) where
  bot := ⟨fun _ ↦ ⊥, measurable_const, fun _ ↦ bot_ne_top⟩
  bot_le _ _ := bot_le
@[simp, grind =] theorem coe_bot : ⇑(⊥ : BorelBotFun E) = fun _ ↦ (⊥ : EReal) := by rfl
@[simp, grind =] theorem bot_apply (x : E) : (⊥ : BorelBotFun E) x = ⊥ := by rfl

/-- The identically zero function in `BorelBotFun E`. -/
instance instZero : Zero (BorelBotFun E) where
  zero := ⟨0, measurable_const, fun _ ↦ EReal.zero_ne_top⟩
@[simp, grind =] theorem coe_zero : ⇑(0 : BorelBotFun E) = 0 := by rfl
@[simp, grind =] theorem zero_apply (x : E) : (0 : BorelBotFun E) x = 0 := by rfl

/-- `BorelBotFun E` is a distributive lattice under pointwise `⊔` and `⊓`. -/
instance instDistribLattice : DistribLattice (BorelBotFun E) where
  sup f g := ⟨fun x ↦ f x ⊔ g x, f.measurable.sup g.measurable,
    fun x ↦ by simp [f.apply_ne_top x, g.apply_ne_top x]⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf f g := ⟨fun x ↦ f x ⊓ g x, f.measurable.inf g.measurable,
    fun x ↦ lt_top_iff_ne_top.1 (lt_of_le_of_lt inf_le_left (f.apply_lt_top x))⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  le_sup_inf _ _ _ _ := le_sup_inf
@[simp, grind =] theorem coe_sup (f g : BorelBotFun E) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := by rfl
@[simp, grind =] theorem sup_apply (f g : BorelBotFun E) (x : E) : (f ⊔ g) x = f x ⊔ g x := by rfl
@[simp, grind =] theorem coe_inf (f g : BorelBotFun E) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := by rfl
@[simp, grind =] theorem inf_apply (f g : BorelBotFun E) (x : E) : (f ⊓ g) x = f x ⊓ g x := by rfl
@[simp, grind =] theorem finset_sup_apply {ι : Type*} (s : Finset ι) (f : ι → BorelBotFun E)
    (x : E) : (s.sup f) x = s.sup (fun i ↦ f i x) := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp [ih]
end Basic

/-! #### Constructors and Operations -/

section Constructors

/-- Constant real-valued function `x ↦ (c : EReal)` in `BorelBotFun E`. -/
def const (E : Type*) [MeasurableSpace E] (c : ℝ) : BorelBotFun E :=
  ⟨fun _ ↦ (c : EReal), measurable_const, fun _ ↦ EReal.coe_ne_top c⟩
theorem const_def (E : Type*) [MeasurableSpace E] (c : ℝ) :
    const E c = ⟨fun _ ↦ (c : EReal), measurable_const, fun _ ↦ EReal.coe_ne_top c⟩ := by rfl

section Operations
variable {E : Type*} [MeasurableSpace E]

@[simp, grind =] theorem coe_const (c : ℝ) : ⇑(const E c) = fun _ ↦ (c : EReal) := by rfl
@[simp, grind =] theorem const_apply (c : ℝ) (x : E) : const E c x = (c : EReal) := by rfl
@[simp, grind =] theorem const_zero : const E 0 = 0 := by ext x; simp
/-- `BorelBotFun.const E` is monotone in `c : ℝ`. -/
theorem const_mono : Monotone (const E) := fun _ _ h _ ↦ EReal.coe_le_coe_iff.2 h

/-- Translation of `f : BorelBotFun E` by a real constant `c : ℝ` (`x ↦ f x + c`). -/
def addConst (f : BorelBotFun E) (c : ℝ) : BorelBotFun E :=
  ⟨fun x ↦ f x + (c : EReal), f.measurable.add measurable_const,
    fun x ↦ EReal.add_ne_top (f.apply_ne_top x) (EReal.coe_ne_top c)⟩
theorem addConst_def (f : BorelBotFun E) (c : ℝ) :
    f.addConst c = ⟨fun x ↦ f x + (c : EReal), f.measurable.add measurable_const,
      fun x ↦ EReal.add_ne_top (f.apply_ne_top x) (EReal.coe_ne_top c)⟩ := by rfl
@[simp, grind =] theorem addConst_apply (f : BorelBotFun E) (c : ℝ) (x : E) :
    f.addConst c x = f x + (c : EReal) := by rfl
@[simp, grind =] theorem addConst_zero (f : BorelBotFun E) : f.addConst 0 = f := by ext x; simp
@[simp, grind =] theorem addConst_addConst (f : BorelBotFun E) (c d : ℝ) :
    (f.addConst c).addConst d = f.addConst (c + d) := by ext x; simp [EReal.coe_add, add_assoc]
@[simp, grind =] theorem bot_addConst (c : ℝ) : (⊥ : BorelBotFun E).addConst c = ⊥ := by ext x; simp
@[simp, grind =] theorem zero_addConst (c : ℝ) : (0 : BorelBotFun E).addConst c = const E c := by
  ext x; simp

/-- Nonnegative real scaling returns a value avoiding `⊤` whenever the input avoids `⊤`. -/
theorem coe_mul_ne_top_of_nonneg {t : ℝ} (ht : 0 ≤ t) {y : EReal} (hy : y ≠ ⊤) :
    (t : EReal) * y ≠ ⊤ := by
  induction y with
  | bot =>
    rcases ht.eq_or_lt with rfl | ht'; · simp
    rw [EReal.coe_mul_bot_of_pos ht']; exact bot_ne_top
  | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact (hy rfl).elim

/-- Nonnegative real scaling `x ↦ (t : EReal) * f x` on `BorelBotFun E` for `0 ≤ t`, implementing
the convention $-\infty \cdot 0 = 0$ via `(0 : EReal) * ⊥ = 0`. -/
def posSMul (t : ℝ) (ht : 0 ≤ t) (f : BorelBotFun E) : BorelBotFun E :=
  ⟨fun x ↦ (t : EReal) * f x, measurable_const.mul f.measurable,
    fun x ↦ coe_mul_ne_top_of_nonneg ht (f.apply_ne_top x)⟩
theorem posSMul_def (t : ℝ) (ht : 0 ≤ t) (f : BorelBotFun E) :
    f.posSMul t ht = ⟨fun x ↦ (t : EReal) * f x, measurable_const.mul f.measurable,
      fun x ↦ coe_mul_ne_top_of_nonneg ht (f.apply_ne_top x)⟩ := by rfl
@[simp, grind =] theorem posSMul_apply (t : ℝ) (ht : 0 ≤ t) (f : BorelBotFun E) (x : E) :
    f.posSMul t ht x = (t : EReal) * f x := by rfl
@[simp, grind =] theorem posSMul_zero_left (f : BorelBotFun E) : f.posSMul 0 le_rfl = 0 := by
  ext x; simp
@[simp, grind =] theorem posSMul_one (f : BorelBotFun E) : f.posSMul 1 zero_le_one = f := by
  ext x; simp

/-- Pointwise convex combination `x ↦ t * f x + (1 - t) * g x` in `BorelBotFun E` for `0 ≤ t ≤ 1`.
Neither summand attains `⊤`, so their sum avoids `⊤`. -/
def convexComb (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f g : BorelBotFun E) : BorelBotFun E :=
  ⟨fun x ↦ (t : EReal) * f x + ((1 - t : ℝ) : EReal) * g x,
    (measurable_const.mul f.measurable).add (measurable_const.mul g.measurable),
    fun x ↦ EReal.add_ne_top (coe_mul_ne_top_of_nonneg ht0 (f.apply_ne_top x))
      (coe_mul_ne_top_of_nonneg (sub_nonneg.2 ht1) (g.apply_ne_top x))⟩
theorem convexComb_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f g : BorelBotFun E) :
    f.convexComb t ht0 ht1 g = ⟨fun x ↦ (t : EReal) * f x + ((1 - t : ℝ) : EReal) * g x,
      (measurable_const.mul f.measurable).add (measurable_const.mul g.measurable),
      fun x ↦ EReal.add_ne_top (coe_mul_ne_top_of_nonneg ht0 (f.apply_ne_top x))
        (coe_mul_ne_top_of_nonneg (sub_nonneg.2 ht1) (g.apply_ne_top x))⟩ := by rfl
@[simp, grind =]
theorem convexComb_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f g : BorelBotFun E) (x : E) :
    f.convexComb t ht0 ht1 g x = (t : EReal) * f x + ((1 - t : ℝ) : EReal) * g x := by rfl
@[simp, grind =] theorem convexComb_zero (f g : BorelBotFun E) :
    f.convexComb 0 le_rfl zero_le_one g = g := by ext x; simp
@[simp, grind =] theorem convexComb_one (f g : BorelBotFun E) :
    f.convexComb 1 zero_le_one le_rfl g = f := by ext x; simp

/-- Embedding of a measurable real-valued map `f : E → ℝ` into `BorelBotFun E`. -/
def ofMeasurableReal (f : E → ℝ) (hf : Measurable f) : BorelBotFun E :=
  ⟨fun x ↦ (f x : EReal), hf.coe_real_ereal, fun x ↦ EReal.coe_ne_top (f x)⟩
theorem ofMeasurableReal_def (f : E → ℝ) (hf : Measurable f) :
    ofMeasurableReal f hf =
      ⟨fun x ↦ (f x : EReal), hf.coe_real_ereal, fun x ↦ EReal.coe_ne_top (f x)⟩ := by rfl
@[simp, grind =] theorem ofMeasurableReal_apply (f : E → ℝ) (hf : Measurable f) (x : E) :
    ofMeasurableReal f hf x = (f x : EReal) := by rfl

/-- Embedding of a bundled continuous real-valued map `f : C(E, ℝ)` into `BorelBotFun E`. -/
def ofContinuousMap [TopologicalSpace E] [OpensMeasurableSpace E] (f : C(E, ℝ)) : BorelBotFun E :=
  ofMeasurableReal f f.continuous.measurable
theorem ofContinuousMap_def [TopologicalSpace E] [OpensMeasurableSpace E] (f : C(E, ℝ)) :
    ofContinuousMap f = ofMeasurableReal f f.continuous.measurable := by rfl
@[simp, grind =] theorem ofContinuousMap_apply [TopologicalSpace E] [OpensMeasurableSpace E]
    (f : C(E, ℝ)) (x : E) : ofContinuousMap f x = (f x : EReal) := by rfl

/-- Bundled `BorelBotFun E` constructed from a lower semicontinuous function `f : E → EReal`
avoiding `⊤`. -/
def ofLSC [TopologicalSpace E] [OpensMeasurableSpace E] (f : E → EReal)
    (hf : LowerSemicontinuous f) (htop : ∀ x, f x ≠ ⊤) : BorelBotFun E := ⟨f, hf.measurable, htop⟩
theorem ofLSC_def [TopologicalSpace E] [OpensMeasurableSpace E] (f : E → EReal)
    (hf : LowerSemicontinuous f) (htop : ∀ x, f x ≠ ⊤) :
    ofLSC f hf htop = ⟨f, hf.measurable, htop⟩ := by rfl
@[simp, grind =] theorem ofLSC_apply [TopologicalSpace E] [OpensMeasurableSpace E] (f : E → EReal)
    (hf : LowerSemicontinuous f) (htop : ∀ x, f x ≠ ⊤) (x : E) : ofLSC f hf htop x = f x := by rfl

/-- Bundled `BorelBotFun E` constructed from an upper semicontinuous function `f : E → EReal`
avoiding `⊤`. -/
def ofUSC [TopologicalSpace E] [OpensMeasurableSpace E] (f : E → EReal)
    (hf : UpperSemicontinuous f) (htop : ∀ x, f x ≠ ⊤) : BorelBotFun E := ⟨f, hf.measurable, htop⟩
theorem ofUSC_def [TopologicalSpace E] [OpensMeasurableSpace E] (f : E → EReal)
    (hf : UpperSemicontinuous f) (htop : ∀ x, f x ≠ ⊤) :
    ofUSC f hf htop = ⟨f, hf.measurable, htop⟩ := by rfl
@[simp, grind =] theorem ofUSC_apply [TopologicalSpace E] [OpensMeasurableSpace E] (f : E → EReal)
    (hf : UpperSemicontinuous f) (htop : ∀ x, f x ≠ ⊤) (x : E) : ofUSC f hf htop x = f x := by rfl
end Operations

/-- Extended-real indicator $-\infty 1_{A^c} \in B(E)$, taking value `0` on `A` and `⊥` on `Aᶜ`. -/
def complIndicatorBot (E : Type*) [MeasurableSpace E] (A : Set E) (hA : MeasurableSet A) :
    BorelBotFun E where
  toFun x := @ite EReal (x ∈ A) (Classical.propDecidable _) 0 ⊥
  measurable' := Measurable.ite hA measurable_const measurable_const
  ne_top' x := by classical by_cases hx : x ∈ A <;> simp [hx]
theorem complIndicatorBot_def (E : Type*) [MeasurableSpace E] (A : Set E) (hA : MeasurableSet A) :
    complIndicatorBot E A hA =
      ⟨fun x ↦ @ite EReal (x ∈ A) (Classical.propDecidable _) 0 ⊥,
        Measurable.ite hA measurable_const measurable_const,
        fun x ↦ by classical by_cases hx : x ∈ A <;> simp [hx]⟩ := by rfl

/-- Constant indicator $c 1_A - \infty 1_{A^c} \in B(E)$, taking value `(c : EReal)` on `A` and
`⊥` on `Aᶜ`. -/
def constIndicatorBot (E : Type*) [MeasurableSpace E] (c : ℝ) (A : Set E) (hA : MeasurableSet A) :
    BorelBotFun E := (complIndicatorBot E A hA).addConst c
theorem constIndicatorBot_def (E : Type*) [MeasurableSpace E] (c : ℝ) (A : Set E)
    (hA : MeasurableSet A) :
    constIndicatorBot E c A hA = (complIndicatorBot E A hA).addConst c := by rfl

section IndicatorsAndTruncations

variable {E : Type*} [MeasurableSpace E]

@[simp, grind =] theorem complIndicatorBot_apply (A : Set E) (hA : MeasurableSet A) (x : E) :
    complIndicatorBot E A hA x = @ite EReal (x ∈ A) (Classical.propDecidable _) 0 ⊥ := by rfl

/-- `complIndicatorBot E A hA` evaluates to `0` on `A`. -/
theorem complIndicatorBot_apply_of_mem {A : Set E} (hA : MeasurableSet A) {x : E} (hx : x ∈ A) :
    complIndicatorBot E A hA x = 0 := by classical simp [hx]

/-- `complIndicatorBot E A hA` evaluates to `⊥` outside `A`. -/
theorem complIndicatorBot_apply_of_notMem {A : Set E} (hA : MeasurableSet A) {x : E} (hx : x ∉ A) :
    complIndicatorBot E A hA x = ⊥ := by classical simp [hx]

@[simp, grind =]
theorem complIndicatorBot_empty (h : MeasurableSet (∅ : Set E)) : complIndicatorBot E ∅ h = ⊥ := by
  ext x; simp

@[simp, grind =]
theorem complIndicatorBot_univ (h : MeasurableSet (Set.univ : Set E)) :
    complIndicatorBot E Set.univ h = 0 := by ext x; simp

/-- Monotonicity of `complIndicatorBot` with respect to set inclusion. -/
theorem complIndicatorBot_mono {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : complIndicatorBot E A hA ≤ complIndicatorBot E B hB := by
  intro x; classical by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [hx]

@[simp, grind =]
theorem complIndicatorBot_union (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : MeasurableSet (A ∪ B)) :
    complIndicatorBot E (A ∪ B) hAB = complIndicatorBot E A hA ⊔ complIndicatorBot E B hB := by
  ext x; classical by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- Masked function $f 1_A - \infty 1_{A^c} \in B(E)$, agreeing with `f` on `A` and taking value
`⊥` (`-∞`) on `Aᶜ`. -/
def indicatorBot (f : BorelBotFun E) (A : Set E) (hA : MeasurableSet A) : BorelBotFun E where
  toFun x := @ite EReal (x ∈ A) (Classical.propDecidable _) (f x) ⊥
  measurable' := f.measurable.ite hA measurable_const
  ne_top' x := by classical by_cases hx : x ∈ A <;> simp [hx, f.apply_ne_top x]

/-- Definitional unfolding of `BorelBotFun.indicatorBot`. -/
theorem indicatorBot_def (f : BorelBotFun E) (A : Set E) (hA : MeasurableSet A) :
    f.indicatorBot A hA =
      ⟨fun x ↦ @ite EReal (x ∈ A) (Classical.propDecidable _) (f x) ⊥,
        f.measurable.ite hA measurable_const,
        fun x ↦ by classical by_cases hx : x ∈ A <;> simp [hx, f.apply_ne_top x]⟩ := by rfl

@[simp, grind =] theorem indicatorBot_apply (f : BorelBotFun E) (A : Set E) (hA : MeasurableSet A)
    (x : E) : f.indicatorBot A hA x = @ite EReal (x ∈ A) (Classical.propDecidable _) (f x) ⊥ := by
  rfl

/-- `f.indicatorBot A hA` agrees with `f` on `A`. -/
theorem indicatorBot_apply_of_mem (f : BorelBotFun E) {A : Set E} (hA : MeasurableSet A) {x : E}
    (hx : x ∈ A) : f.indicatorBot A hA x = f x := by classical simp [hx]

/-- `f.indicatorBot A hA` evaluates to `⊥` outside `A`. -/
theorem indicatorBot_apply_of_notMem (f : BorelBotFun E) {A : Set E} (hA : MeasurableSet A)
    {x : E} (hx : x ∉ A) : f.indicatorBot A hA x = ⊥ := by classical simp [hx]

/-- `f.indicatorBot A hA` is pointwise bounded above by `f`. -/
theorem indicatorBot_le (f : BorelBotFun E) (A : Set E) (hA : MeasurableSet A) :
    f.indicatorBot A hA ≤ f := by intro x; classical by_cases hx : x ∈ A <;> simp [hx]

/-- Monotonicity of `indicatorBot` in both the function and the set. -/
theorem indicatorBot_mono {f g : BorelBotFun E} (hfg : f ≤ g) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    f.indicatorBot A hA ≤ g.indicatorBot B hB := by
  intro x; classical by_cases hx : x ∈ A
  · simp [hx, hAB hx, hfg x]
  · simp [hx]

@[simp, grind =] theorem zero_indicatorBot (A : Set E) (hA : MeasurableSet A) :
    (0 : BorelBotFun E).indicatorBot A hA = complIndicatorBot E A hA := by ext x; rfl

@[simp, grind =] theorem constIndicatorBot_apply (c : ℝ) (A : Set E) (hA : MeasurableSet A)
    (x : E) : constIndicatorBot E c A hA x =
      @ite EReal (x ∈ A) (Classical.propDecidable _) (c : EReal) ⊥ := by
  classical by_cases hx : x ∈ A <;> simp [constIndicatorBot_def, hx]

@[simp, grind =] theorem const_indicatorBot (c : ℝ) (A : Set E) (hA : MeasurableSet A) :
    (const E c).indicatorBot A hA = constIndicatorBot E c A hA := by
  ext x; classical by_cases hx : x ∈ A <;> simp [hx]

/-- Upper truncation $f \wedge c \in B(E)$ at a real level `c : ℝ`. -/
def minConst (f : BorelBotFun E) (c : ℝ) : BorelBotFun E := f ⊓ const E c
theorem minConst_def (f : BorelBotFun E) (c : ℝ) : f.minConst c = f ⊓ const E c := by rfl
@[simp, grind =] theorem minConst_apply (f : BorelBotFun E) (c : ℝ) (x : E) :
    f.minConst c x = f x ⊓ (c : EReal) := by rfl
/-- `f.minConst c` is pointwise at most `f`. -/
theorem minConst_le (f : BorelBotFun E) (c : ℝ) : f.minConst c ≤ f := inf_le_left
/-- `f.minConst c` is pointwise bounded above by `(c : EReal)`. -/
theorem minConst_le_const (f : BorelBotFun E) (c : ℝ) : f.minConst c ≤ const E c := inf_le_right

/-- Lower truncation $f \vee c \in B(E)$ at a real level `c : ℝ`. -/
def maxConst (f : BorelBotFun E) (c : ℝ) : BorelBotFun E := f ⊔ const E c
theorem maxConst_def (f : BorelBotFun E) (c : ℝ) : f.maxConst c = f ⊔ const E c := by rfl
@[simp, grind =] theorem maxConst_apply (f : BorelBotFun E) (c : ℝ) (x : E) :
    f.maxConst c x = f x ⊔ (c : EReal) := by rfl
/-- `f` is pointwise at most `f.maxConst c`. -/
theorem le_maxConst (f : BorelBotFun E) (c : ℝ) : f ≤ f.maxConst c := le_sup_left
end IndicatorsAndTruncations
end Constructors

/-! #### Semicontinuity and Boundedness Subclasses -/
section Subclasses
variable {E : Type*} [MeasurableSpace E]

/-- Membership in $\bar{B}(E)$: `f : BorelBotFun E` is bounded above by a real constant. -/
def IsBoundedAbove (f : BorelBotFun E) : Prop := ∃ M : ℝ, ∀ x, f x ≤ (M : EReal)
theorem isBoundedAbove_def (f : BorelBotFun E) :
    f.IsBoundedAbove ↔ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal) := Iff.rfl
@[simp, grind =] theorem isBoundedAbove_iff {f : BorelBotFun E} :
    f.IsBoundedAbove ↔ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal) := Iff.rfl
/-- Every upper truncation `f.minConst c` belongs to $\bar{B}(E)$. -/
theorem isBoundedAbove_minConst (f : BorelBotFun E) (c : ℝ) : (f.minConst c).IsBoundedAbove :=
  ⟨c, fun x ↦ by simp⟩
/-- Every constant function `const E c` belongs to $\bar{B}(E)$. -/
theorem isBoundedAbove_const (c : ℝ) : (const E c).IsBoundedAbove := ⟨c, fun _ ↦ le_rfl⟩
/-- `⊥` belongs to $\bar{B}(E)$. -/
theorem isBoundedAbove_bot : (⊥ : BorelBotFun E).IsBoundedAbove := ⟨0, fun _ ↦ bot_le⟩
/-- `0` belongs to $\bar{B}(E)$. -/
theorem isBoundedAbove_zero : (0 : BorelBotFun E).IsBoundedAbove := ⟨0, fun _ ↦ le_rfl⟩
/-- Downward heredity of `IsBoundedAbove`: if `f ≤ g` and `g` is bounded above, so is `f`. -/
theorem IsBoundedAbove.mono {f g : BorelBotFun E} (hg : g.IsBoundedAbove) (hfg : f ≤ g) :
    f.IsBoundedAbove := let ⟨M, hM⟩ := hg; ⟨M, fun x ↦ (hfg x).trans (hM x)⟩

section TopologicalSubclasses
variable [TopologicalSpace E]

/-- Membership in $L(E)$: `f : BorelBotFun E` is lower semicontinuous as a map `E → EReal`. -/
def IsLSC (f : BorelBotFun E) : Prop := LowerSemicontinuous (f : E → EReal)
theorem isLSC_def (f : BorelBotFun E) : f.IsLSC ↔ LowerSemicontinuous (f : E → EReal) := Iff.rfl
@[simp, grind =] theorem isLSC_iff {f : BorelBotFun E} :
    f.IsLSC ↔ LowerSemicontinuous (f : E → EReal) := Iff.rfl

/-- Membership in $U(E)$: `f : BorelBotFun E` is upper semicontinuous as a map `E → EReal`. -/
def IsUSC (f : BorelBotFun E) : Prop := UpperSemicontinuous (f : E → EReal)
theorem isUSC_def (f : BorelBotFun E) : f.IsUSC ↔ UpperSemicontinuous (f : E → EReal) := Iff.rfl
@[simp, grind =] theorem isUSC_iff {f : BorelBotFun E} :
    f.IsUSC ↔ UpperSemicontinuous (f : E → EReal) := Iff.rfl

/-- Membership in $C(E) = U(E) \cap L(E)$: `f : BorelBotFun E` is continuous into `EReal`. -/
def IsCont (f : BorelBotFun E) : Prop := Continuous (f : E → EReal)
theorem isCont_def (f : BorelBotFun E) : f.IsCont ↔ Continuous (f : E → EReal) := Iff.rfl
@[simp, grind =] theorem isCont_iff_isUSC_and_isLSC {f : BorelBotFun E} :
    f.IsCont ↔ f.IsUSC ∧ f.IsLSC := by
  rw [isCont_def, isUSC_def, isLSC_def, continuous_iff_lower_upperSemicontinuous, and_comm]
/-- Every `IsCont` function is `IsUSC`. -/
theorem IsCont.isUSC {f : BorelBotFun E} (hf : f.IsCont) : f.IsUSC := hf.upperSemicontinuous
/-- Every `IsCont` function is `IsLSC`. -/
theorem IsCont.isLSC {f : BorelBotFun E} (hf : f.IsCont) : f.IsLSC := hf.lowerSemicontinuous

/-- Membership in $\bar{C}(E) = C(E) \cap \bar{B}(E)$: `f : BorelBotFun E` is continuous and
bounded above. -/
def IsBoundedAboveCont (f : BorelBotFun E) : Prop := f.IsCont ∧ f.IsBoundedAbove
theorem isBoundedAboveCont_def (f : BorelBotFun E) :
    f.IsBoundedAboveCont ↔ f.IsCont ∧ f.IsBoundedAbove := Iff.rfl
@[simp, grind =] theorem isBoundedAboveCont_iff {f : BorelBotFun E} :
    f.IsBoundedAboveCont ↔ f.IsCont ∧ f.IsBoundedAbove := Iff.rfl

/-- Constant functions `const E c` are continuous (`IsCont`). -/
theorem isCont_const (c : ℝ) : (const E c).IsCont := continuous_const
/-- `0 : BorelBotFun E` is continuous (`IsCont`). -/
theorem isCont_zero : (0 : BorelBotFun E).IsCont := continuous_const
/-- `⊥ : BorelBotFun E` is continuous (`IsCont`). -/
theorem isCont_bot : (⊥ : BorelBotFun E).IsCont := continuous_const

/-- `ofContinuousMap f` belongs to $C(E)$ (`IsCont`). -/
theorem isCont_ofContinuousMap [OpensMeasurableSpace E] (f : C(E, ℝ)) :
    (ofContinuousMap f).IsCont := continuous_coe_real_ereal.comp f.continuous

/-- `ofLSC f hf htop` belongs to $L(E)$ (`IsLSC`). -/
theorem isLSC_ofLSC [OpensMeasurableSpace E] (f : E → EReal) (hf : LowerSemicontinuous f)
    (htop : ∀ x, f x ≠ ⊤) : (ofLSC f hf htop).IsLSC := hf

/-- `ofUSC f hf htop` belongs to $U(E)$ (`IsUSC`). -/
theorem isUSC_ofUSC [OpensMeasurableSpace E] (f : E → EReal) (hf : UpperSemicontinuous f)
    (htop : ∀ x, f x ≠ ⊤) : (ofUSC f hf htop).IsUSC := hf

/-- Pointwise binary supremum preserves `IsLSC`. -/
theorem IsLSC.sup {f g : BorelBotFun E} (hf : f.IsLSC) (hg : g.IsLSC) : (f ⊔ g).IsLSC :=
  LowerSemicontinuous.sup hf hg
/-- Pointwise binary infimum preserves `IsLSC`. -/
theorem IsLSC.inf {f g : BorelBotFun E} (hf : f.IsLSC) (hg : g.IsLSC) : (f ⊓ g).IsLSC :=
  LowerSemicontinuous.inf hf hg
/-- Pointwise binary supremum preserves `IsUSC`. -/
theorem IsUSC.sup {f g : BorelBotFun E} (hf : f.IsUSC) (hg : g.IsUSC) : (f ⊔ g).IsUSC :=
  UpperSemicontinuous.sup hf hg
/-- Pointwise binary infimum preserves `IsUSC`. -/
theorem IsUSC.inf {f g : BorelBotFun E} (hf : f.IsUSC) (hg : g.IsUSC) : (f ⊓ g).IsUSC :=
  UpperSemicontinuous.inf hf hg

/-- Translation by a real constant preserves `IsLSC`. -/
theorem IsLSC.addConst {f : BorelBotFun E} (hf : f.IsLSC) (c : ℝ) : (f.addConst c).IsLSC :=
  hf.add' lowerSemicontinuous_const fun _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot c)) (.inr (EReal.coe_ne_top c))

/-- Translation by a real constant preserves `IsUSC`. -/
theorem IsUSC.addConst {f : BorelBotFun E} (hf : f.IsUSC) (c : ℝ) : (f.addConst c).IsUSC :=
  hf.add' upperSemicontinuous_const fun _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot c)) (.inr (EReal.coe_ne_top c))

/-- Masking an `IsLSC` function by an open set `U` produces an `IsLSC` function. -/
theorem isLSC_indicatorBot_of_isOpen {f : BorelBotFun E} (hf : f.IsLSC) {U : Set E}
    (hU : MeasurableSet U) (hUo : IsOpen U) : (f.indicatorBot U hU).IsLSC := by
  rw [isLSC_def, lowerSemicontinuous_iff_isOpen_preimage]; intro y
  have hpre : (f.indicatorBot U hU : E → EReal) ⁻¹' Set.Ioi y = U ∩ f ⁻¹' Set.Ioi y := by
    ext x; classical by_cases hx : x ∈ U <;> simp [hx]
  exact hpre ▸ hUo.inter (hf.isOpen_preimage y)

/-- For an open measurable set `U`, `complIndicatorBot E U hU` ($-\infty 1_{U^c}$) is lower
semicontinuous. -/
theorem isLSC_complIndicatorBot_of_isOpen {U : Set E} (hU : MeasurableSet U) (hUo : IsOpen U) :
    (complIndicatorBot E U hU).IsLSC :=
  zero_indicatorBot U hU ▸ isLSC_indicatorBot_of_isOpen isCont_zero.isLSC hU hUo

/-- For an open measurable set `U`, `constIndicatorBot E c U hU` ($c 1_U - \infty 1_{U^c}$) is
lower semicontinuous. -/
theorem isLSC_constIndicatorBot_of_isOpen (c : ℝ) {U : Set E} (hU : MeasurableSet U)
    (hUo : IsOpen U) : (constIndicatorBot E c U hU).IsLSC :=
  (isLSC_complIndicatorBot_of_isOpen hU hUo).addConst c

/-- Masking an `IsUSC` function by a closed set `C` produces an `IsUSC` function. -/
theorem isUSC_indicatorBot_of_isClosed {f : BorelBotFun E} (hf : f.IsUSC) {C : Set E}
    (hC : MeasurableSet C) (hCc : IsClosed C) : (f.indicatorBot C hC).IsUSC := by
  rw [isUSC_def, upperSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊥ with rfl | hy
  · have hpre : (f.indicatorBot C hC : E → EReal) ⁻¹' Set.Ici ⊥ = Set.univ := by ext x; simp
    exact hpre ▸ isClosed_univ
  · have hpre : (f.indicatorBot C hC : E → EReal) ⁻¹' Set.Ici y = C ∩ f ⁻¹' Set.Ici y := by
      ext x; classical by_cases hx : x ∈ C <;> simp [hx, hy]
    exact hpre ▸ hCc.inter (hf.isClosed_preimage y)

/-- For a closed measurable set `C`, `complIndicatorBot E C hC` ($-\infty 1_{C^c}$) is upper
semicontinuous. -/
theorem isUSC_complIndicatorBot_of_isClosed {C : Set E} (hC : MeasurableSet C)
    (hCc : IsClosed C) : (complIndicatorBot E C hC).IsUSC :=
  zero_indicatorBot C hC ▸ isUSC_indicatorBot_of_isClosed isCont_zero.isUSC hC hCc

/-- If `f : BorelBotFun E` is lower semicontinuous, then its strict superlevel truncation
$f 1_{\{f > c\}} - \infty 1_{\{f \le c\}}$ is lower semicontinuous. -/
theorem isLSC_indicatorBot_gt {f : BorelBotFun E} (hf : f.IsLSC) (c : ℝ)
    (hmeas : MeasurableSet {x : E | (c : EReal) < f x} := f.measurableSet_gt (c : EReal)) :
    (f.indicatorBot {x : E | (c : EReal) < f x} hmeas).IsLSC :=
  isLSC_indicatorBot_of_isOpen hf hmeas (hf.isOpen_preimage (c : EReal))

/-- Upper truncation `f.minConst c` preserves continuity (`IsCont`). -/
theorem IsCont.minConst {f : BorelBotFun E} (hf : f.IsCont) (c : ℝ) : (f.minConst c).IsCont :=
  hf.inf (isCont_const c)

/-- Upper truncation `f.minConst c` maps any continuous `f ∈ C(E)` into $\bar{C}(E)$
(`IsBoundedAboveCont`). -/
theorem IsCont.isBoundedAboveCont_minConst {f : BorelBotFun E} (hf : f.IsCont) (c : ℝ) :
    (f.minConst c).IsBoundedAboveCont :=
  ⟨hf.minConst c, isBoundedAbove_minConst f c⟩

end TopologicalSubclasses

end Subclasses

end BorelBotFun

/-! ### 2. Concentrations, Maxitivity, Weak Maxitivity, and Tightness -/

section Concentrations

/-- A set function `J : Set E → EReal` on a measurable space `E` is a *concentration* if
`J ∅ = ⊥` (`-∞`), `J Set.univ = 0`, and `J` is monotone across measurable sets. -/
structure IsConcentration {E : Type*} [MeasurableSpace E] (J : Set E → EReal) : Prop where
  /-- Normalization on the empty set: $J_\emptyset = -\infty$. -/
  map_empty : J ∅ = ⊥
  /-- Normalization on the full space: $J_E = 0$. -/
  map_univ : J Set.univ = 0
  /-- Monotonicity on measurable sets: $J_A \le J_B$ whenever $A \subseteq B$. -/
  mono : ∀ ⦃A B : Set E⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → J A ≤ J B
theorem isConcentration_def {E : Type*} [MeasurableSpace E] (J : Set E → EReal) :
    IsConcentration J ↔ J ∅ = ⊥ ∧ J Set.univ = 0 ∧
      ∀ ⦃A B : Set E⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → J A ≤ J B :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_univ, h.mono⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
@[grind =] theorem isConcentration_iff {E : Type*} [MeasurableSpace E] {J : Set E → EReal} :
    IsConcentration J ↔ J ∅ = ⊥ ∧ J Set.univ = 0 ∧
      ∀ ⦃A B : Set E⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → J A ≤ J B :=
  isConcentration_def J

namespace IsConcentration
variable {E : Type*} [MeasurableSpace E] {J : Set E → EReal}
/-- Every measurable set has nonpositive concentration: $J_A \le 0$. -/
theorem le_zero (hJ : IsConcentration J) {A : Set E} (hA : MeasurableSet A) : J A ≤ 0 :=
  hJ.map_univ ▸ hJ.mono hA MeasurableSet.univ (Set.subset_univ A)
/-- Every measurable set has concentration strictly below `⊤`. -/
theorem ne_top (hJ : IsConcentration J) {A : Set E} (hA : MeasurableSet A) : J A ≠ ⊤ :=
  lt_top_iff_ne_top.1 (lt_of_le_of_lt (hJ.le_zero hA) EReal.zero_lt_top)
/-- Any space carrying a concentration is nonempty, since `J ∅ = ⊥ ≠ 0 = J Set.univ`. -/
theorem nonempty (hJ : IsConcentration J) : Nonempty E := by
  by_contra! hEmpty
  have huniv : (Set.univ : Set E) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim x
  exact EReal.zero_ne_bot (by rw [← hJ.map_univ, huniv, hJ.map_empty])
end IsConcentration

/-- A concentration `J : Set E → EReal` is *maxitive* if $J_{A \cup B} \le J_A \vee J_B$ for all
measurable sets `A, B`. -/
structure IsMaxitiveConcentration {E : Type*} [MeasurableSpace E]
    (J : Set E → EReal) : Prop extends IsConcentration J where
  /-- Binary union sub-maxitivity on measurable sets. -/
  map_union_le : ∀ ⦃A B : Set E⦄, MeasurableSet A → MeasurableSet B → J (A ∪ B) ≤ J A ⊔ J B
theorem isMaxitiveConcentration_def {E : Type*} [MeasurableSpace E] (J : Set E → EReal) :
    IsMaxitiveConcentration J ↔ IsConcentration J ∧
      ∀ ⦃A B : Set E⦄, MeasurableSet A → MeasurableSet B → J (A ∪ B) ≤ J A ⊔ J B :=
  ⟨fun h ↦ ⟨h.toIsConcentration, h.map_union_le⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
@[grind =] theorem isMaxitiveConcentration_iff {E : Type*} [MeasurableSpace E]
    {J : Set E → EReal} :
    IsMaxitiveConcentration J ↔ IsConcentration J ∧
      ∀ ⦃A B : Set E⦄, MeasurableSet A → MeasurableSet B → J (A ∪ B) ≤ J A ⊔ J B :=
  isMaxitiveConcentration_def J

namespace IsMaxitiveConcentration
variable {E : Type*} [MeasurableSpace E] {J : Set E → EReal}
/-- Exact binary union maxitivity $J_{A \cup B} = J_A \vee J_B$ on measurable sets. -/
theorem map_union_eq (hJ : IsMaxitiveConcentration J) {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : J (A ∪ B) = J A ⊔ J B :=
  le_antisymm (hJ.map_union_le hA hB)
    (sup_le (hJ.mono hA (hA.union hB) Set.subset_union_left)
      (hJ.mono hB (hA.union hB) Set.subset_union_right))
/-- Finite union sub-maxitivity of a maxitive concentration over any `s : Finset ι`. -/
theorem map_biUnion_finset_le {ι : Type*} (hJ : IsMaxitiveConcentration J) (s : Finset ι)
    {A : ι → Set E} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    J (⋃ i ∈ s, A i) ≤ s.sup (fun i ↦ J (A i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp [hJ.map_empty]
  | insert a t _ ih =>
    have ha : MeasurableSet (A a) := hA a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (hJ.map_union_le ha (t.measurableSet_biUnion ht)).trans (sup_le_sup_left (ih ht) _)
/-- Exact finite union maxitivity of a maxitive concentration over any `s : Finset ι`. -/
theorem map_biUnion_finset_eq {ι : Type*} (hJ : IsMaxitiveConcentration J) (s : Finset ι)
    {A : ι → Set E} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    J (⋃ i ∈ s, A i) = s.sup (fun i ↦ J (A i)) :=
  le_antisymm (hJ.map_biUnion_finset_le s hA) <| Finset.sup_le fun i hi ↦
    hJ.mono (hA i hi) (s.measurableSet_biUnion hA) (Set.subset_biUnion_of_mem hi)
end IsMaxitiveConcentration

/-- A concentration `J : Set E → EReal` on a topological measurable space `E` is *weakly maxitive*
if for every closed set `C ⊆ E` and finite open cover `C ⊆ ⋃ i : Fin N, O i`, one has
$J_C \le \bigvee_{i = 1}^N J_{O_i}$. -/
structure IsWeaklyMaxitiveConcentration {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (J : Set E → EReal) : Prop extends IsConcentration J where
  /-- Closed-by-open finite cover bound indexed by `Fin N`. -/
  map_closed_le_sup_open : ∀ ⦃C : Set E⦄, IsClosed C → ∀ (N : ℕ) (O : Fin N → Set E),
    (∀ i, IsOpen (O i)) → C ⊆ (⋃ i, O i) → J C ≤ Finset.univ.sup (fun i ↦ J (O i))
theorem isWeaklyMaxitiveConcentration_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (J : Set E → EReal) :
    IsWeaklyMaxitiveConcentration J ↔ IsConcentration J ∧
      ∀ ⦃C : Set E⦄, IsClosed C → ∀ (N : ℕ) (O : Fin N → Set E),
        (∀ i, IsOpen (O i)) → C ⊆ (⋃ i, O i) → J C ≤ Finset.univ.sup (fun i ↦ J (O i)) :=
  ⟨fun h ↦ ⟨h.toIsConcentration, h.map_closed_le_sup_open⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
@[grind =] theorem isWeaklyMaxitiveConcentration_iff {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {J : Set E → EReal} :
    IsWeaklyMaxitiveConcentration J ↔ IsConcentration J ∧
      ∀ ⦃C : Set E⦄, IsClosed C → ∀ (N : ℕ) (O : Fin N → Set E),
        (∀ i, IsOpen (O i)) → C ⊆ (⋃ i, O i) → J C ≤ Finset.univ.sup (fun i ↦ J (O i)) :=
  isWeaklyMaxitiveConcentration_def J

/-- `Finset`-indexed open cover bound for a weakly maxitive concentration. -/
theorem IsWeaklyMaxitiveConcentration.map_closed_le_finset_sup_open {E ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {J : Set E → EReal}
    (hJ : IsWeaklyMaxitiveConcentration J) {C : Set E} (hC : IsClosed C) (s : Finset ι)
    {O : ι → Set E} (hO : ∀ i ∈ s, IsOpen (O i)) (hcov : C ⊆ ⋃ i ∈ s, O i) :
    J C ≤ s.sup (fun i ↦ J (O i)) := by
  classical
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  have hcov' : C ⊆ ⋃ k : Fin s.card, O (e k).1 := fun x hx ↦ by
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨e.symm ⟨i, his⟩, by simpa using hxi⟩
  refine (hJ.map_closed_le_sup_open hC s.card (fun k ↦ O (e k).1)
    (fun k ↦ hO (e k).1 (e k).2) hcov').trans (Finset.sup_le fun k _ ↦ ?_)
  exact Finset.le_sup (f := fun i ↦ J (O i)) (e k).2

/-- Every maxitive concentration on an `[OpensMeasurableSpace E]` is weakly maxitive. -/
theorem IsMaxitiveConcentration.isWeaklyMaxitiveConcentration {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal}
    (hJ : IsMaxitiveConcentration J) : IsWeaklyMaxitiveConcentration J where
  toIsConcentration := hJ.toIsConcentration
  map_closed_le_sup_open C hC N O hO hcov := by
    have hmeasO : ∀ i ∈ (Finset.univ : Finset (Fin N)), MeasurableSet (O i) :=
      fun i _ ↦ (hO i).measurableSet
    have hcov' : C ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin N)), O i := by simpa using hcov
    exact (hJ.mono hC.measurableSet (Finset.univ.measurableSet_biUnion hmeasO) hcov').trans
      (hJ.map_biUnion_finset_le Finset.univ hmeasO)

/-- A set function `J : Set E → EReal` is *tight* if for every `n : ℕ` there exists a compact set
`K ⊆ E` such that $J_{K^c} < -n$. -/
def IsTightConcentration {E : Type*} [TopologicalSpace E] (J : Set E → EReal) : Prop :=
  ∀ n : ℕ, ∃ K : Set E, IsCompact K ∧ J Kᶜ < -((n : ℝ) : EReal)

/-- Definitional unfolding of `IsTightConcentration`. -/
theorem isTightConcentration_def {E : Type*} [TopologicalSpace E] (J : Set E → EReal) :
    IsTightConcentration J ↔ ∀ n : ℕ, ∃ K : Set E, IsCompact K ∧ J Kᶜ < -((n : ℝ) : EReal) :=
  Iff.rfl

/-- Real-threshold characterization of `IsTightConcentration`: for every real `M : ℝ`, there exists
a compact set `K ⊆ E` with $J_{K^c} < -M$. -/
theorem isTightConcentration_iff_real {E : Type*} [TopologicalSpace E] {J : Set E → EReal} :
    IsTightConcentration J ↔ ∀ M : ℝ, ∃ K : Set E, IsCompact K ∧ J Kᶜ < -((M : ℝ) : EReal) := by
  refine ⟨fun hJ M ↦ ?_, fun hJ n ↦ hJ n⟩
  obtain ⟨n, hn⟩ := exists_nat_ge M
  obtain ⟨K, hK, hKc⟩ := hJ n
  exact ⟨K, hK, hKc.trans_le (EReal.neg_le_neg_iff.2 (EReal.coe_le_coe_iff.2 hn))⟩

end Concentrations

/-! ### 3. Cattaneo Convex Integral and Properties `(b1)`–`(b7)` -/

section ConvexIntegral

variable {E : Type*} [MeasurableSpace E]

/-- Cattaneo's *convex integral* $\phi_J(f) = \sup_{c \in \mathbb{R}} \{c + J_{\{f > c\}}\}$ of
`f : BorelBotFun E` with respect to a set function `J : Set E → EReal`. -/
def convexIntegral (J : Set E → EReal) (f : BorelBotFun E) : EReal :=
  ⨆ c : ℝ, ((c : EReal) + J {x | (c : EReal) < f x})

/-- Definitional unfolding of `convexIntegral`. -/
theorem convexIntegral_def (J : Set E → EReal) (f : BorelBotFun E) :
    convexIntegral J f = ⨆ c : ℝ, ((c : EReal) + J {x | (c : EReal) < f x}) := by rfl

private lemma tendsto_coe_sub_inv_nat_add (c : ℝ) (z : EReal) :
    Tendsto (fun n : ℕ ↦ (((c - (n : ℝ)⁻¹ : ℝ) : EReal) + z)) atTop (𝓝 ((c : EReal) + z)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ (((c - (n : ℝ)⁻¹ : ℝ) : EReal))) atTop (𝓝 (c : EReal)) :=
    EReal.tendsto_coe.2 (by simpa using tendsto_const_nhds.sub hinv)
  exact (EReal.continuousAt_add (.inl (EReal.coe_ne_top c))
    (.inl (EReal.coe_ne_bot c))).tendsto.comp (hc.prodMk_nhds tendsto_const_nhds)

/-- **Non-strict threshold characterization (Footnote 6)**: for any concentration `J`, replacing
`{f > c}` by `{f ≥ c}` leaves `convexIntegral J f` unchanged. -/
theorem convexIntegral_eq_iSup_ge {J : Set E → EReal} (hJ : IsConcentration J)
    (f : BorelBotFun E) :
    convexIntegral J f = ⨆ c : ℝ, ((c : EReal) + J {x | (c : EReal) ≤ f x}) := by
  refine le_antisymm (iSup_mono fun c ↦ add_le_add le_rfl <|
    hJ.mono (f.measurableSet_gt c) (f.measurableSet_ge c) fun _ (hx : (c : EReal) < _) ↦ hx.le)
    (iSup_le fun c ↦ le_of_tendsto (tendsto_coe_sub_inv_nat_add c _)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by omega))
  have hsub : {x | (c : EReal) ≤ f x} ⊆ {x | (((c - (n : ℝ)⁻¹ : ℝ) : EReal) < f x)} :=
    fun x hx ↦ (EReal.coe_lt_coe_iff.2 (sub_lt_self c hpos)).trans_le hx
  exact (add_le_add le_rfl (hJ.mono (f.measurableSet_ge _) (f.measurableSet_gt _) hsub)).trans
    (le_iSup (fun d : ℝ ↦ (d : EReal) + J {x | (d : EReal) < f x}) (c - (n : ℝ)⁻¹))

/-- **Property `(b3)` (translation invariance)**: $\phi_J(f + d) = \phi_J(f) + d$ for every real
constant `d : ℝ`. -/
@[simp, grind =]
theorem convexIntegral_addConst (J : Set E → EReal) (f : BorelBotFun E) (d : ℝ) :
    convexIntegral J (f.addConst d) = convexIntegral J f + (d : EReal) := by
  have hlt : ∀ (c : ℝ) (y : EReal),
      (c : EReal) < y + (d : EReal) ↔ (((c - d : ℝ) : EReal) < y) := fun c y ↦ by
    induction y with
    | bot => simp
    | coe _ => norm_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot d)]
      exact iff_of_true (EReal.coe_lt_top c) (EReal.coe_lt_top (c - d))
  simp only [convexIntegral_def, BorelBotFun.addConst_apply, hlt]
  rw [← (Equiv.addRight d).iSup_comp]
  have hterm : ∀ u : ℝ,
      ((((Equiv.addRight d) u : ℝ) : EReal) +
          J {x | (((Equiv.addRight d u - d : ℝ) : EReal) < f x)}) =
        ((u : EReal) + J {x | (u : EReal) < f x}) - ((-d : ℝ) : EReal) := fun u ↦ by
    simp only [Equiv.coe_addRight, add_sub_cancel_right, EReal.coe_add, EReal.coe_neg]
    rw [sub_eq_add_neg, neg_neg]; abel
  rw [iSup_congr hterm, EReal.iSup_sub_coe, sub_eq_add_neg, EReal.coe_neg, neg_neg]

/-- **Property `(b1)`**: for any concentration `J` and measurable set `A`,
$\phi_J(-\infty 1_{A^c}) = J_A$. -/
@[simp, grind =]
theorem convexIntegral_complIndicatorBot {J : Set E → EReal} (hJ : IsConcentration J)
    {A : Set E} (hA : MeasurableSet A) :
    convexIntegral J (BorelBotFun.complIndicatorBot E A hA) = J A := by
  refine le_antisymm (iSup_le fun c ↦ ?_) ?_
  · rcases le_or_gt 0 c with hc | hc
    · have hempty : {x | (c : EReal) < BorelBotFun.complIndicatorBot E A hA x} = ∅ := by
        ext x; classical by_cases hx : x ∈ A <;> simp [hx, hc]
      rw [hempty, hJ.map_empty]; simp
    · have hset : {x | (c : EReal) < BorelBotFun.complIndicatorBot E A hA x} = A := by
        ext x; classical by_cases hx : x ∈ A <;> simp [hx, hc]
      rw [hset]
      exact (add_le_add (EReal.coe_neg'.2 hc).le le_rfl).trans_eq (zero_add (J A))
  · refine le_of_tendsto (by simpa using tendsto_coe_sub_inv_nat_add 0 (J A))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hset : {x | (((-(n : ℝ)⁻¹ : ℝ) : EReal) <
        BorelBotFun.complIndicatorBot E A hA x)} = A := by
      ext x; classical by_cases hx : x ∈ A <;> simp [hx, hn0]
    refine (le_iSup
      (fun d : ℝ ↦ (d : EReal) + J {x | (d : EReal) < BorelBotFun.complIndicatorBot E A hA x})
      (-(n : ℝ)⁻¹)).trans_eq' ?_
    rw [hset, EReal.coe_neg]

@[simp, grind =]
theorem convexIntegral_constIndicatorBot {J : Set E → EReal} (hJ : IsConcentration J) (c : ℝ)
    {A : Set E} (hA : MeasurableSet A) :
    convexIntegral J (BorelBotFun.constIndicatorBot E c A hA) = (c : EReal) + J A := by
  rw [BorelBotFun.constIndicatorBot_def, convexIntegral_addConst,
    convexIntegral_complIndicatorBot hJ hA, add_comm]

@[simp, grind =] theorem convexIntegral_bot {J : Set E → EReal} (hJ : IsConcentration J) :
    convexIntegral J ⊥ = ⊥ := by simp [convexIntegral_def, hJ.map_empty]

/-- **Property `(b2)` (normalization)**: $\phi_J(0) = 0$ for any concentration `J`. -/
@[simp, grind =] theorem convexIntegral_zero {J : Set E → EReal} (hJ : IsConcentration J) :
    convexIntegral J 0 = 0 := by
  rw [← BorelBotFun.complIndicatorBot_univ MeasurableSet.univ,
    convexIntegral_complIndicatorBot hJ MeasurableSet.univ, hJ.map_univ]

@[simp, grind =]
theorem convexIntegral_const {J : Set E → EReal} (hJ : IsConcentration J) (c : ℝ) :
    convexIntegral J (BorelBotFun.const E c) = (c : EReal) := by
  rw [← BorelBotFun.zero_addConst c, convexIntegral_addConst, convexIntegral_zero hJ, zero_add]

/-- **Property `(b4)` (monotonicity)**: $\phi_J(f) \le \phi_J(g)$ whenever $f \le g$ and `J` is a
concentration. -/
theorem convexIntegral_mono {J : Set E → EReal} (hJ : IsConcentration J) {f g : BorelBotFun E}
    (hfg : f ≤ g) : convexIntegral J f ≤ convexIntegral J g :=
  iSup_mono fun c ↦ add_le_add le_rfl <|
    hJ.mono (f.measurableSet_gt c) (g.measurableSet_gt c) fun x hx ↦ lt_of_lt_of_le hx (hfg x)

/-- Every function `f ∈ \bar{B}(E)` bounded above by a real constant has `convexIntegral J f ≠ ⊤`
for any concentration `J`. -/
theorem convexIntegral_ne_top_of_isBoundedAbove {J : Set E → EReal} (hJ : IsConcentration J)
    {f : BorelBotFun E} (hf : f.IsBoundedAbove) : convexIntegral J f ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hf
  have hle : convexIntegral J f ≤ (M : EReal) :=
    (convexIntegral_mono hJ (f := f) (g := BorelBotFun.const E M) hM).trans_eq
      (convexIntegral_const hJ M)
  exact lt_top_iff_ne_top.1 (lt_of_le_of_lt hle (EReal.coe_lt_top M))

@[simp, grind =]
theorem convexIntegral_maxConst {J : Set E → EReal} (hJ : IsConcentration J)
    (f : BorelBotFun E) (d : ℝ) :
    convexIntegral J (f.maxConst d) = convexIntegral J f ⊔ (d : EReal) := by
  refine le_antisymm (iSup_le fun c ↦ ?_) (sup_le (convexIntegral_mono hJ (f.le_maxConst d)) ?_)
  · rcases le_or_gt d c with hdc | hcd
    · have hset : {x | (c : EReal) < f.maxConst d x} = {x | (c : EReal) < f x} := by
        ext x; simp [BorelBotFun.maxConst_apply, not_lt.2 hdc]
      rw [hset]
      exact (le_iSup (fun r : ℝ ↦ (r : EReal) + J {x | (r : EReal) < f x}) c).trans le_sup_left
    · have hset : {x | (c : EReal) < f.maxConst d x} = Set.univ := by
        ext x; simp [BorelBotFun.maxConst_apply, hcd]
      rw [hset, hJ.map_univ, add_zero]
      exact (EReal.coe_le_coe_iff.2 hcd.le).trans le_sup_right
  · rw [← convexIntegral_const hJ d]; exact convexIntegral_mono hJ le_sup_right

/-- **Property `(b5)`, upper truncation**: $\lim_{n \to \infty} \phi_J(f \wedge n) = \phi_J(f)$ for
any concentration `J`. -/
theorem tendsto_convexIntegral_minConst_nat {J : Set E → EReal} (hJ : IsConcentration J)
    (f : BorelBotFun E) :
    Tendsto (fun n : ℕ ↦ convexIntegral J (f.minConst n)) atTop (𝓝 (convexIntegral J f)) := by
  have hmono : Monotone (fun n : ℕ ↦ convexIntegral J (f.minConst n)) := fun _ _ hmn ↦
    convexIntegral_mono hJ (inf_le_inf_left f (BorelBotFun.const_mono (Nat.cast_le.2 hmn)))
  have hsup : (⨆ n : ℕ, convexIntegral J (f.minConst n)) = convexIntegral J f := by
    refine le_antisymm
      (iSup_le fun n ↦ convexIntegral_mono hJ (f.minConst_le n)) (iSup_le fun c ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have hset : {x | (c : EReal) < f.minConst n x} = {x | (c : EReal) < f x} := by
      ext x
      simp only [BorelBotFun.minConst_apply, Set.mem_ofPred_eq, lt_inf_iff, and_iff_left_iff_imp]
      intro _; exact EReal.coe_lt_coe_iff.2 hn
    refine le_iSup_of_le n ?_; rw [← hset]
    exact le_iSup (fun r : ℝ ↦ (r : EReal) + J {x | (r : EReal) < f.minConst n x}) c
  exact hsup ▸ tendsto_atTop_iSup hmono

/-- **Property `(b5)`, lower truncation**: $\lim_{n \to \infty} \phi_J(f \vee -n) = \phi_J(f)$ for
any concentration `J`. -/
theorem tendsto_convexIntegral_maxConst_neg_nat {J : Set E → EReal} (hJ : IsConcentration J)
    (f : BorelBotFun E) :
    Tendsto (fun n : ℕ ↦ convexIntegral J (f.maxConst (-(n : ℝ)))) atTop
      (𝓝 (convexIntegral J f)) := by
  have hanti : Antitone (fun n : ℕ ↦ convexIntegral J (f.maxConst (-(n : ℝ)))) := fun _ _ hmn ↦
    convexIntegral_mono hJ
      (sup_le_sup_left (BorelBotFun.const_mono (neg_le_neg (Nat.cast_le.2 hmn))) f)
  have hinf : (⨅ n : ℕ, convexIntegral J (f.maxConst (-(n : ℝ)))) = convexIntegral J f := by
    refine le_antisymm ?_ (le_iInf fun n ↦ convexIntegral_mono hJ (f.le_maxConst _))
    by_contra! hlt
    obtain ⟨r, hfr, hri⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have hvn : convexIntegral J (f.maxConst (-(n : ℝ))) < (r : EReal) := by
      rw [convexIntegral_maxConst hJ]
      exact sup_lt_iff.2 ⟨hfr, EReal.coe_lt_coe_iff.2 (neg_lt.1 hn)⟩
    exact (lt_of_le_of_lt (iInf_le _ n) hvn).not_gt hri
  exact hinf ▸ tendsto_atTop_iInf hanti

/-- **Property `(b6)` (maxitivity)**: if `J` is a maxitive concentration, then
$\phi_J(f \vee g) \le \phi_J(f) \vee \phi_J(g)$. -/
theorem convexIntegral_sup_le {J : Set E → EReal} (hJ : IsMaxitiveConcentration J)
    (f g : BorelBotFun E) :
    convexIntegral J (f ⊔ g) ≤ convexIntegral J f ⊔ convexIntegral J g := by
  refine iSup_le fun c ↦ ?_
  have hunion : {x | (c : EReal) < (f ⊔ g) x} =
      {x | (c : EReal) < f x} ∪ {x | (c : EReal) < g x} := by ext x; simp
  have hle : J {x | (c : EReal) < (f ⊔ g) x} ≤
      J {x | (c : EReal) < f x} ⊔ J {x | (c : EReal) < g x} :=
    hunion ▸ hJ.map_union_le (f.measurableSet_gt c) (g.measurableSet_gt c)
  refine (add_le_add le_rfl hle).trans ?_
  rcases le_total (J {x | (c : EReal) < f x}) (J {x | (c : EReal) < g x}) with h | h
  · rw [sup_eq_right.2 h]
    exact (le_iSup (fun r : ℝ ↦ (r : EReal) + J {x | (r : EReal) < g x}) c).trans le_sup_right
  · rw [sup_eq_left.2 h]
    exact (le_iSup (fun r : ℝ ↦ (r : EReal) + J {x | (r : EReal) < f x}) c).trans le_sup_left

@[simp, grind =]
theorem convexIntegral_sup_eq {J : Set E → EReal} (hJ : IsMaxitiveConcentration J)
    (f g : BorelBotFun E) :
    convexIntegral J (f ⊔ g) = convexIntegral J f ⊔ convexIntegral J g :=
  le_antisymm (convexIntegral_sup_le hJ f g)
    (sup_le (convexIntegral_mono hJ.toIsConcentration le_sup_left)
      (convexIntegral_mono hJ.toIsConcentration le_sup_right))

private lemma add_J_gt_le_of_convexIntegral_le {J : Set E → EReal} {f : BorelBotFun E}
    {a c m : ℝ} (hf : convexIntegral J f ≤ (a : EReal)) :
    (c : EReal) + J {x | (((a + (c - m) : ℝ) : EReal) < f x)} ≤ (m : EReal) := by
  have h1 := (le_iSup (fun r : ℝ ↦ (r : EReal) + J {x | (r : EReal) < f x}) (a + (c - m))).trans hf
  have h2 := add_le_add h1 (le_refl (((m - a : ℝ) : EReal)))
  have hcm : (((a + (c - m) : ℝ) : EReal) + ((m - a : ℝ) : EReal)) = (c : EReal) := by
    norm_cast; ring
  have hma : (a : EReal) + ((m - a : ℝ) : EReal) = (m : EReal) := by norm_cast; ring
  rwa [add_right_comm, hcm, hma] at h2

/-- **Property `(b7)`, real-bound / epigraph convexity**: if `J` is a maxitive concentration,
$\phi_J(f) \le a$, and $\phi_J(g) \le b$ for real numbers `a, b : ℝ`, then
$\phi_J(t f + (1 - t) g) \le t a + (1 - t) b$ for all $0 \le t \le 1$. -/
theorem convexIntegral_convexComb_le_of_le {J : Set E → EReal} (hJ : IsMaxitiveConcentration J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {f g : BorelBotFun E} {a b : ℝ}
    (hf : convexIntegral J f ≤ (a : EReal)) (hg : convexIntegral J g ≤ (b : EReal)) :
    convexIntegral J (f.convexComb t ht0 ht1 g) ≤ ((t * a + (1 - t) * b : ℝ) : EReal) := by
  let m : ℝ := t * a + (1 - t) * b
  refine iSup_le fun c ↦ ?_
  rcases le_or_gt c m with hcm | hmc
  · exact (add_le_add le_rfl
      (hJ.le_zero ((f.convexComb t ht0 ht1 g).measurableSet_gt _))).trans
      ((add_zero (c : EReal)).trans_le (EReal.coe_le_coe_iff.2 hcm))
  · let s : ℝ := c - m
    have hsub : {x | (c : EReal) < f.convexComb t ht0 ht1 g x} ⊆
        {x | (((a + s : ℝ) : EReal) < f x)} ∪ {x | (((b + s : ℝ) : EReal) < g x)} := by
      intro x (hx : (c : EReal) < _); by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      refine hx.not_ge ?_
      calc
        (t : EReal) * f x + ((1 - t : ℝ) : EReal) * g x
          ≤ (t : EReal) * ((a + s : ℝ) : EReal) +
              ((1 - t : ℝ) : EReal) * ((b + s : ℝ) : EReal) :=
            add_le_add (mul_le_mul_of_nonneg_left hnot.1 (EReal.coe_nonneg.2 ht0))
              (mul_le_mul_of_nonneg_left hnot.2 (EReal.coe_nonneg.2 (sub_nonneg.2 ht1)))
        _ = ((t * (a + s) + (1 - t) * (b + s) : ℝ) : EReal) := by norm_cast
        _ = (c : EReal) := by congr 1; simp [s, m]; ring
    have hJunion : J {x | (c : EReal) < f.convexComb t ht0 ht1 g x} ≤
        J {x | (((a + s : ℝ) : EReal) < f x)} ⊔ J {x | (((b + s : ℝ) : EReal) < g x)} :=
      (hJ.mono ((f.convexComb t ht0 ht1 g).measurableSet_gt _)
        ((f.measurableSet_gt _).union (g.measurableSet_gt _)) hsub).trans
        (hJ.map_union_le (f.measurableSet_gt _) (g.measurableSet_gt _))
    refine (add_le_add le_rfl hJunion).trans ?_
    rcases le_total (J {x | (((a + s : ℝ) : EReal) < f x)})
        (J {x | (((b + s : ℝ) : EReal) < g x)}) with h | h
    · rw [sup_eq_right.2 h]; exact add_J_gt_le_of_convexIntegral_le hg
    · rw [sup_eq_left.2 h]; exact add_J_gt_le_of_convexIntegral_le hf

/-- Moreau upper addition $x \dotplus y = -((-x) + (-y))$ on `EReal`, agreeing with `x + y` away
from `(⊥, ⊤)` and `(⊤, ⊥)` and satisfying `⊥ ∔ ⊤ = ⊤ ∔ ⊥ = ⊤` (matching Cattaneo [2016, Thm. 7]). -/
def erealUpperAdd (x y : EReal) : EReal := -((-x) + (-y))

/-- Definitional unfolding of `erealUpperAdd`. -/
theorem erealUpperAdd_def (x y : EReal) : erealUpperAdd x y = -((-x) + (-y)) := by rfl

@[simp, grind =] theorem erealUpperAdd_coe (a b : ℝ) :
    erealUpperAdd (a : EReal) (b : EReal) = ((a + b : ℝ) : EReal) := by
  simp [erealUpperAdd_def, ← EReal.coe_neg, ← EReal.coe_add, add_comm]
@[simp, grind =] theorem erealUpperAdd_zero_left (y : EReal) : erealUpperAdd 0 y = y := by
  simp [erealUpperAdd_def]
@[simp, grind =] theorem erealUpperAdd_zero_right (x : EReal) : erealUpperAdd x 0 = x := by
  simp [erealUpperAdd_def]
@[simp, grind =] theorem erealUpperAdd_top_left (y : EReal) : erealUpperAdd ⊤ y = ⊤ := by
  induction y <;> simp [erealUpperAdd_def]
@[simp, grind =] theorem erealUpperAdd_top_right (x : EReal) : erealUpperAdd x ⊤ = ⊤ := by
  induction x <;> simp [erealUpperAdd_def]

/-- `erealUpperAdd x y` agrees with standard `EReal` addition `x + y` whenever `(x, y)` is neither
`(⊥, ⊤)` nor `(⊤, ⊥)`. -/
theorem erealUpperAdd_eq_add {x y : EReal} (h₁ : ¬ (x = ⊥ ∧ y = ⊤)) (h₂ : ¬ (x = ⊤ ∧ y = ⊥)) :
    erealUpperAdd x y = x + y := by
  induction x <;> induction y <;>
    simp_all [erealUpperAdd_def, ← EReal.coe_neg, ← EReal.coe_add, add_comm]

private lemma eq_bot_of_forall_le_coe {x : EReal} (h : ∀ r : ℝ, x ≤ (r : EReal)) : x = ⊥ := by
  induction x with
  | bot => rfl
  | coe r => exact absurd (EReal.coe_le_coe_iff.1 (h (r - 1))) (by linarith)
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top 0))

private lemma convexIntegral_convexComb_eq_bot_left {J : Set E → EReal}
    (hJ : IsMaxitiveConcentration J) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {f g : BorelBotFun E} (hf : convexIntegral J f = ⊥) {b : ℝ}
    (hg : convexIntegral J g ≤ (b : EReal)) :
    convexIntegral J (f.convexComb t ht0.le ht1 g) = ⊥ :=
  eq_bot_of_forall_le_coe fun r ↦ by
    let a : ℝ := (r - (1 - t) * b) / t
    refine (convexIntegral_convexComb_le_of_le hJ ht0.le ht1 (a := a) (b := b)
      (by simp [hf]) hg).trans (EReal.coe_le_coe_iff.2 ?_)
    have hta : t * a = r - (1 - t) * b := mul_div_cancel₀ _ ht0.ne'; linarith

private lemma convexIntegral_convexComb_eq_bot_right {J : Set E → EReal}
    (hJ : IsMaxitiveConcentration J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {f g : BorelBotFun E} {a : ℝ} (hf : convexIntegral J f ≤ (a : EReal))
    (hg : convexIntegral J g = ⊥) :
    convexIntegral J (f.convexComb t ht0 ht1.le g) = ⊥ :=
  eq_bot_of_forall_le_coe fun r ↦ by
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    let b : ℝ := (r - t * a) / (1 - t)
    refine (convexIntegral_convexComb_le_of_le hJ ht0 ht1.le (a := a) (b := b)
      hf (by simp [hg])).trans (EReal.coe_le_coe_iff.2 ?_)
    have htb : (1 - t) * b = r - t * a := mul_div_cancel₀ _ h1t.ne'; linarith

/-- **Property `(b7)`, unconditional Moreau upper-addition form**: for any maxitive concentration
`J`, $0 \le t \le 1$, and $f, g \in B(E)$,
$\phi_J(t f + (1 - t) g) \le (t \phi_J(f)) \dotplus ((1 - t) \phi_J(g))$. -/
theorem convexIntegral_convexComb_le_erealUpperAdd {J : Set E → EReal}
    (hJ : IsMaxitiveConcentration J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (f g : BorelBotFun E) :
    convexIntegral J (f.convexComb t ht0 ht1 g) ≤
      erealUpperAdd ((t : EReal) * convexIntegral J f)
        (((1 - t : ℝ) : EReal) * convexIntegral J g) := by
  rcases ht0.eq_or_lt with rfl | ht0'; · simp
  rcases ht1.eq_or_lt with rfl | ht1'; · simp
  have h1t : 0 < 1 - t := sub_pos.2 ht1'
  cases hf : convexIntegral J f with
  | top => rw [EReal.coe_mul_top_of_pos ht0']; simp
  | bot =>
    cases hg : convexIntegral J g with
    | top => rw [EReal.coe_mul_top_of_pos h1t]; simp
    | bot =>
      exact (convexIntegral_convexComb_eq_bot_left hJ ht0' ht1 hf (b := 0) (by simp [hg])).trans_le
        bot_le
    | coe b =>
      exact (convexIntegral_convexComb_eq_bot_left hJ ht0' ht1 hf (b := b) (by simp [hg])).trans_le
        bot_le
  | coe a =>
    cases hg : convexIntegral J g with
    | top => rw [EReal.coe_mul_top_of_pos h1t]; simp
    | bot =>
      exact (convexIntegral_convexComb_eq_bot_right hJ ht0 ht1' (a := a) (by simp [hf]) hg).trans_le
        bot_le
    | coe b =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, erealUpperAdd_coe]
      exact convexIntegral_convexComb_le_of_le hJ ht0 ht1 (by simp [hf]) (by simp [hg])

private lemma coe_pos_mul_eq_bot_iff {s : ℝ} (hs : 0 < s) {z : EReal} :
    (s : EReal) * z = ⊥ ↔ z = ⊥ := by
  induction z <;> simp [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, hs, ← EReal.coe_mul]

private lemma coe_pos_mul_eq_top_iff {s : ℝ} (hs : 0 < s) {z : EReal} :
    (s : EReal) * z = ⊤ ↔ z = ⊤ := by
  induction z <;> simp [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, hs, ← EReal.coe_mul]

/-- **Property `(b7)`, standard `EReal` addition form**: whenever $(\phi_J(f), \phi_J(g))$ avoids
the opposite-infinity pairs `(⊥, ⊤)` and `(⊤, ⊥)`,
$\phi_J(t f + (1 - t) g) \le t \phi_J(f) + (1 - t) \phi_J(g)$. -/
theorem convexIntegral_convexComb_le {J : Set E → EReal} (hJ : IsMaxitiveConcentration J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {f g : BorelBotFun E}
    (h₁ : ¬ (convexIntegral J f = ⊥ ∧ convexIntegral J g = ⊤))
    (h₂ : ¬ (convexIntegral J f = ⊤ ∧ convexIntegral J g = ⊥)) :
    convexIntegral J (f.convexComb t ht0 ht1 g) ≤
      (t : EReal) * convexIntegral J f + ((1 - t : ℝ) : EReal) * convexIntegral J g := by
  refine (convexIntegral_convexComb_le_erealUpperAdd hJ ht0 ht1 f g).trans_eq
    (erealUpperAdd_eq_add ?_ ?_)
  · rintro ⟨hA, hB⟩
    rcases ht0.eq_or_lt with rfl | ht0'; · simp at hA
    rcases ht1.eq_or_lt with rfl | ht1'; · simp at hB
    exact h₁ ⟨(coe_pos_mul_eq_bot_iff ht0').1 hA, (coe_pos_mul_eq_top_iff (sub_pos.2 ht1')).1 hB⟩
  · rintro ⟨hA, hB⟩
    rcases ht0.eq_or_lt with rfl | ht0'; · simp at hA
    rcases ht1.eq_or_lt with rfl | ht1'; · simp at hB
    exact h₂ ⟨(coe_pos_mul_eq_top_iff ht0').1 hA, (coe_pos_mul_eq_bot_iff (sub_pos.2 ht1')).1 hB⟩

/-- **Property `(b7)` on $\bar{B}(E)$**: for bounded-above functions `f, g : BorelBotFun E`,
standard `EReal` convexity holds unconditionally. -/
theorem convexIntegral_convexComb_le_of_isBoundedAbove {J : Set E → EReal}
    (hJ : IsMaxitiveConcentration J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f g : BorelBotFun E} (hf : f.IsBoundedAbove) (hg : g.IsBoundedAbove) :
    convexIntegral J (f.convexComb t ht0 ht1 g) ≤
      (t : EReal) * convexIntegral J f + ((1 - t : ℝ) : EReal) * convexIntegral J g :=
  convexIntegral_convexComb_le hJ ht0 ht1
    (fun h ↦ convexIntegral_ne_top_of_isBoundedAbove hJ.toIsConcentration hg h.2)
    (fun h ↦ convexIntegral_ne_top_of_isBoundedAbove hJ.toIsConcentration hf h.1)

end ConvexIntegral

/-! ### 4. Duality Bounds, Minimal Rate Function, Representation, and Bryc's Proposition -/

section DualityAndRateFunction

private lemma neg_coe_biInf {α : Type*} (S : Set α) (I : α → ℝ≥0∞) :
    -((⨅ x ∈ S, I x : ℝ≥0∞) : EReal) = ⨆ x ∈ S, -(I x : EReal) := by
  simp_rw [EReal.coe_ennreal_iInf]
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.neg_le_neg_iff.2 (biInf_le _ hx))
  rw [EReal.neg_le]
  refine le_iInf₂ fun x hx ↦ ?_
  simpa using EReal.neg_le_neg_iff.2 (le_iSup₂ (f := fun y (_ : y ∈ S) ↦ -(I y : EReal)) x hx)

private lemma coe_add_iSup {ι : Sort*} (c : ℝ) (g : ι → EReal) :
    (c : EReal) + (⨆ i, g i) = ⨆ i, ((c : EReal) + g i) := by
  have hrew : ∀ z : EReal, (c : EReal) + z = z - ((-c : ℝ) : EReal) := fun z ↦ by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]
  simp_rw [hrew]; exact (EReal.iSup_sub_coe g (-c)).symm

private lemma sub_le_comm_of_ne_top {y a b : EReal} (hy : y ≠ ⊤) :
    y - a ≤ b ↔ y - b ≤ a := by
  induction y with
  | bot => simp
  | coe _ => exact EReal.coe_sub_le_comm
  | top => exact (hy rfl).elim

/-- **Open/LSC duality equivalence (`\eqref{eq:LowerLDP}` ↔ `\eqref{eq:LowerLP}`)**: for a
concentration `J` on `[OpensMeasurableSpace E]` and `I : E → ℝ≥0∞`, the open-set lower bound
$-\inf_{x \in O} I(x) \le J_O$ for all open `O` holds if and only if
$\sup_{x \in E} \{f(x) - I(x)\} \le \phi_J(f)$ for all $f \in L(E)$. -/
theorem duality_lower_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J) (I : E → ℝ≥0∞) :
    (∀ O : Set E, IsOpen O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) ↔
      (∀ f : BorelBotFun E, f.IsLSC →
        (⨆ x : E, (f x - (I x : EReal))) ≤ convexIntegral J f) := by
  constructor
  · intro hLDP f hf
    refine iSup_le fun x ↦ ?_
    cases hfx : f x with
    | bot => simp
    | top => exact (f.apply_ne_top x hfx).elim
    | coe a =>
      refine le_of_tendsto (tendsto_coe_sub_inv_nat_add a (-(I x : EReal)))
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by omega))
      let cn : ℝ := a - (n : ℝ)⁻¹
      let On : Set E := {y | (cn : EReal) < f y}
      have hxOn : x ∈ On := by
        change (cn : EReal) < f x; rw [hfx]; exact EReal.coe_lt_coe_iff.2 (sub_lt_self a hpos)
      have hI : -(I x : EReal) ≤ J On :=
        (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (biInf_le (f := I) hxOn))).trans (hLDP On (hf.isOpen_preimage (cn : EReal)))
      exact (add_le_add le_rfl hI).trans
        (le_iSup (fun d : ℝ ↦ (d : EReal) + J {y | (d : EReal) < f y}) cn)
  · intro hLP O hO
    have hOm : MeasurableSet O := hO.measurableSet
    let f := BorelBotFun.complIndicatorBot E O hOm
    have hle := (hLP f (BorelBotFun.isLSC_complIndicatorBot_of_isOpen hOm hO)).trans_eq
      (convexIntegral_complIndicatorBot hJ hOm)
    rw [neg_coe_biInf]
    refine iSup₂_le fun x hx ↦ ?_
    have hfx : f x - (I x : EReal) = -(I x : EReal) := by
      simp [f, BorelBotFun.complIndicatorBot_apply_of_mem hOm hx]
    exact hfx ▸ (le_iSup (fun y : E ↦ f y - (I y : EReal)) x).trans hle

/-- **Closed/USC duality equivalence (`\eqref{eq:UpperLDP}` ↔ `\eqref{eq:UpperLP}`)**: for a
concentration `J` on `[OpensMeasurableSpace E]` and `I : E → ℝ≥0∞`, the closed-set upper bound
$J_C \le -\inf_{x \in C} I(x)$ for all closed `C` holds if and only if
$\phi_J(f) \le \sup_{x \in E} \{f(x) - I(x)\}$ for all $f \in U(E)$. -/
theorem duality_upper_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J) (I : E → ℝ≥0∞) :
    (∀ C : Set E, IsClosed C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) ↔
      (∀ f : BorelBotFun E, f.IsUSC →
        convexIntegral J f ≤ (⨆ x : E, (f x - (I x : EReal)))) := by
  constructor
  · intro hUDP f hf
    rw [convexIntegral_eq_iSup_ge hJ f]
    refine iSup_le fun c ↦ ?_
    let C : Set E := {x | (c : EReal) ≤ f x}
    have hJC : (c : EReal) + J C ≤ (c : EReal) + (⨆ x : C, -(I x.1 : EReal)) := by
      refine add_le_add le_rfl ((hUDP C (hf.isClosed_preimage (c : EReal))).trans_eq ?_)
      rw [neg_coe_biInf, iSup_subtype']
    rw [coe_add_iSup] at hJC
    refine hJC.trans (iSup_le fun x ↦ ?_)
    exact (add_le_add x.2 le_rfl).trans (le_iSup (fun y : E ↦ f y - (I y : EReal)) x.1)
  · intro hUP C hC
    have hCm : MeasurableSet C := hC.measurableSet
    let f := BorelBotFun.complIndicatorBot E C hCm
    have hle : J C ≤ ⨆ x : E, (f x - (I x : EReal)) :=
      (convexIntegral_complIndicatorBot hJ hCm).symm.trans_le
        (hUP f (BorelBotFun.isUSC_complIndicatorBot_of_isClosed hCm hC))
    rw [neg_coe_biInf]
    refine hle.trans (iSup_le fun x ↦ ?_)
    by_cases hx : x ∈ C
    · have hfx : f x - (I x : EReal) = -(I x : EReal) := by
        simp [f, BorelBotFun.complIndicatorBot_apply_of_mem hCm hx]
      exact hfx ▸ le_iSup₂ (f := fun y (_ : y ∈ C) ↦ -(I y : EReal)) x hx
    · simp [f, BorelBotFun.complIndicatorBot_apply_of_notMem hCm hx]

/-- The *minimal rate function* $I_{\min}(x) = \sup_{f \in L(E)} \{f(x) - \phi_J(f)\}$ associated
with `J : Set E → EReal`, valued in `ℝ≥0∞`. -/
def minRateFunction {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (J : Set E → EReal) (x : E) : ℝ≥0∞ :=
  (⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)).toENNReal

/-- Definitional unfolding of `minRateFunction`. -/
theorem minRateFunction_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (J : Set E → EReal) (x : E) :
    minRateFunction J x =
      (⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)).toENNReal := by rfl

@[simp, grind =]
theorem coe_minRateFunction {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {J : Set E → EReal} (hJ : IsConcentration J) (x : E) :
    (minRateFunction J x : EReal) =
      ⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f) := by
  refine EReal.coe_toENNReal ?_
  have h0 : (0 : EReal) = (0 : BorelBotFun E) x - convexIntegral J 0 := by
    simp [convexIntegral_zero hJ]
  exact h0 ▸ le_iSup₂ (f := fun (f : BorelBotFun E) (_ : f.IsLSC) ↦ f x - convexIntegral J f)
    0 BorelBotFun.isCont_zero.isLSC

/-- Lower semicontinuity of `minRateFunction J : E → ℝ≥0∞`. -/
theorem lowerSemicontinuous_minRateFunction {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (J : Set E → EReal) : LowerSemicontinuous (minRateFunction J) := by
  have hterm : ∀ (f : BorelBotFun E), f.IsLSC →
      LowerSemicontinuous (fun x ↦ f x - convexIntegral J f) := fun f hf ↦ by
    simp only [sub_eq_add_neg]
    cases hz : -convexIntegral J f with
    | bot =>
      have hconst : (fun x ↦ f x + (⊥ : EReal)) = fun _ ↦ ⊥ := funext fun _ ↦ EReal.add_bot _
      exact hconst ▸ lowerSemicontinuous_const
    | coe r =>
      exact hf.add' lowerSemicontinuous_const fun _ ↦
        EReal.continuousAt_add (.inr (EReal.coe_ne_bot r)) (.inr (EReal.coe_ne_top r))
    | top =>
      rw [lowerSemicontinuous_iff_isOpen_preimage]; intro a
      rcases eq_or_ne a ⊤ with rfl | ha
      · have hempty : (fun x ↦ f x + (⊤ : EReal)) ⁻¹' Set.Ioi ⊤ = ∅ := by ext x; simp
        exact hempty ▸ isOpen_empty
      · have hpre : (fun x ↦ f x + (⊤ : EReal)) ⁻¹' Set.Ioi a = f ⁻¹' Set.Ioi ⊥ := by
          ext x; simp only [Set.mem_preimage, Set.mem_Ioi]
          cases hfx : f x with
          | bot => simp
          | coe r =>
            rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]
            exact iff_of_true (lt_top_iff_ne_top.2 ha) (EReal.bot_lt_coe r)
          | top => exact (f.apply_ne_top x hfx).elim
        exact hpre ▸ hf.isOpen_preimage ⊥
  have hg : LowerSemicontinuous
      (fun x ↦ ⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)) :=
    lowerSemicontinuous_biSup fun f hf ↦ hterm f hf
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro α
  have hpre : minRateFunction J ⁻¹' Set.Ioi α =
      (fun x ↦ ⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)) ⁻¹'
        Set.Ioi (α : EReal) := by
    ext x
    change α < (⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)).toENNReal ↔
      (α : EReal) < ⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)
    rcases le_or_gt (⨆ (f : BorelBotFun E) (_ : f.IsLSC), (f x - convexIntegral J f)) 0 with hy | hy
    · rw [EReal.toENNReal_of_nonpos hy]
      exact iff_of_false (not_lt_of_ge (zero_le : 0 ≤ α))
        (not_lt.2 (hy.trans (EReal.coe_ennreal_nonneg α)))
    · rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal hy.le]
  exact hpre ▸ hg.isOpen_preimage (α : EReal)

/-- `minRateFunction J` satisfies the lower Laplace bound `\eqref{eq:LowerLP}` for any
concentration `J`. -/
theorem minRateFunction_lowerLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {J : Set E → EReal} (hJ : IsConcentration J) {f : BorelBotFun E} (hf : f.IsLSC) :
    (⨆ x : E, (f x - (minRateFunction J x : EReal))) ≤ convexIntegral J f :=
  iSup_le fun x ↦ (sub_le_comm_of_ne_top (f.apply_ne_top x)).2 <| by
    rw [coe_minRateFunction hJ x]
    exact le_iSup₂ (f := fun (g : BorelBotFun E) (_ : g.IsLSC) ↦ g x - convexIntegral J g) f hf

/-- `minRateFunction J` satisfies the open-set lower bound `\eqref{eq:LowerLDP}` for any
concentration `J` on `[OpensMeasurableSpace E]`. -/
theorem minRateFunction_lowerLDP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J) {O : Set E}
    (hO : IsOpen O) :
    -((⨅ x ∈ O, minRateFunction J x : ℝ≥0∞) : EReal) ≤ J O :=
  (duality_lower_iff hJ (minRateFunction J)).2 (fun _ hf ↦ minRateFunction_lowerLP hJ hf) O hO

/-- Any `I : E → ℝ≥0∞` satisfying `\eqref{eq:LowerLP}` pointwise dominates `minRateFunction J`. -/
theorem minRateFunction_le_of_lowerLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {J : Set E → EReal} {I : E → ℝ≥0∞}
    (hLP : ∀ f : BorelBotFun E, f.IsLSC →
      (⨆ x : E, (f x - (I x : EReal))) ≤ convexIntegral J f) :
    minRateFunction J ≤ I := fun x ↦ by
  rw [minRateFunction_def, ← EReal.toENNReal_coe (x := I x)]
  refine EReal.toENNReal_le_toENNReal (iSup₂_le fun f hf ↦ ?_)
  exact (sub_le_comm_of_ne_top (f.apply_ne_top x)).1
    ((le_iSup (fun y : E ↦ f y - (I y : EReal)) x).trans (hLP f hf))

/-- **Minimality of `minRateFunction J` (`\eqref{eq:LowerLP}` form)**: `minRateFunction J` is the
least function `I : E → ℝ≥0∞` satisfying `\eqref{eq:LowerLP}`. -/
theorem isLeast_minRateFunction_lowerLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {J : Set E → EReal} (hJ : IsConcentration J) :
    IsLeast
      {I : E → ℝ≥0∞ | ∀ f : BorelBotFun E, f.IsLSC →
        (⨆ x : E, (f x - (I x : EReal))) ≤ convexIntegral J f}
      (minRateFunction J) :=
  ⟨fun _ hf ↦ minRateFunction_lowerLP hJ hf, fun _ hI ↦ minRateFunction_le_of_lowerLP hI⟩

/-- **Minimality of `minRateFunction J` (`\eqref{eq:LowerLDP}` form)**: on
`[OpensMeasurableSpace E]`, `minRateFunction J` is the least `I : E → ℝ≥0∞` satisfying
`\eqref{eq:LowerLDP}`. -/
theorem isLeast_minRateFunction_lowerLDP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J) :
    IsLeast
      {I : E → ℝ≥0∞ | ∀ O : Set E, IsOpen O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O}
      (minRateFunction J) :=
  ⟨fun _ hO ↦ minRateFunction_lowerLDP hJ hO,
    fun I hI ↦ minRateFunction_le_of_lowerLP ((duality_lower_iff hJ I).1 hI)⟩

/-- **Minimality of `minRateFunction J` (joint `\eqref{eq:LowerLDP}` & `\eqref{eq:LowerLP}`)**:
`minRateFunction J` is the least `I : E → ℝ≥0∞` satisfying both equivalent lower bounds. -/
theorem isLeast_minRateFunction_lowerLDP_and_lowerLP {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J) :
    IsLeast
      {I : E → ℝ≥0∞ |
        (∀ O : Set E, IsOpen O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) ∧
          (∀ f : BorelBotFun E, f.IsLSC →
            (⨆ x : E, (f x - (I x : EReal))) ≤ convexIntegral J f)}
      (minRateFunction J) :=
  ⟨⟨fun _ hO ↦ minRateFunction_lowerLDP hJ hO, fun _ hf ↦ minRateFunction_lowerLP hJ hf⟩,
    fun _ hI ↦ minRateFunction_le_of_lowerLP hI.2⟩

/-- **Neighborhood-basis representation of `minRateFunction`**: for any concentration `J` on
`[OpensMeasurableSpace E]`, point `x : E`, and open neighborhood basis `(𝓝 x).HasBasis p U`,
$-I_{\min}(x) = \inf_{U \in \mathcal{U}_x} J_U$. -/
theorem neg_coe_minRateFunction_eq_biInf_basis {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J) (x : E)
    {ι : Sort*} {p : ι → Prop} {U : ι → Set E} (hbasis : (𝓝 x).HasBasis p U)
    (hopen : ∀ i, p i → IsOpen (U i)) :
    -((minRateFunction J x : EReal)) = ⨅ (i : ι) (_ : p i), J (U i) := by
  refine le_antisymm (le_iInf₂ fun i hi ↦ ?_) ?_
  · have hxU : x ∈ U i := mem_of_mem_nhds (hbasis.mem_of_mem hi)
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (biInf_le (f := minRateFunction J) hxU))).trans
        (minRateFunction_lowerLDP hJ (hopen i hi))
  · rw [EReal.le_neg, coe_minRateFunction hJ x]
    refine iSup₂_le fun f hf ↦ ?_
    rw [EReal.le_neg]
    cases hfx : f x with
    | bot => simp
    | top => exact (f.apply_ne_top x hfx).elim
    | coe a =>
      rw [EReal.neg_coe_sub]
      refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot a))
        (.inl (EReal.coe_ne_top a))).2 ?_
      rw [add_comm]
      refine le_of_tendsto (tendsto_coe_sub_inv_nat_add a _)
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by omega))
      let cn : ℝ := a - (n : ℝ)⁻¹
      have hlt_a : (cn : EReal) < f x := by
        rw [hfx]; exact EReal.coe_lt_coe_iff.2 (sub_lt_self a hpos)
      have hnhds : {y : E | (cn : EReal) < f y} ∈ 𝓝 x :=
        (hf.isOpen_preimage (cn : EReal)).mem_nhds hlt_a
      obtain ⟨i, hi, hsub⟩ := hbasis.mem_iff.1 hnhds
      have hJU : (⨅ (j : ι) (_ : p j), J (U j)) ≤ J {y : E | (cn : EReal) < f y} :=
        (iInf₂_le (f := fun j (_ : p j) ↦ J (U j)) i hi).trans
          (hJ.mono (hopen i hi).measurableSet (f.measurableSet_gt _) hsub)
      exact (add_le_add le_rfl hJU).trans
        (le_iSup (fun d : ℝ ↦ (d : EReal) + J {y | (d : EReal) < f y}) cn)

/-- Specialization of the open-neighborhood representation to all open neighborhoods of `x`:
$-I_{\min}(x) = \inf \{J_U \mid U \text{ open}, x \in U\}$. -/
theorem neg_coe_minRateFunction_eq_biInf_isOpen {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J)
    (x : E) :
    -((minRateFunction J x : EReal)) = ⨅ (U : Set E) (_ : IsOpen U ∧ x ∈ U), J U := by
  have hb : (𝓝 x).HasBasis (fun U : Set E ↦ IsOpen U ∧ x ∈ U) (fun U ↦ U) := by
    simpa only [and_comm] using nhds_basis_opens x
  exact neg_coe_minRateFunction_eq_biInf_basis hJ x hb fun _ h ↦ h.1

/-- **Closed-set upper bound for tight weakly maxitive concentrations**: on a Hausdorff space with
`[OpensMeasurableSpace E]`, if `J` is weakly maxitive and tight, then `minRateFunction J` satisfies
`\eqref{eq:UpperLDP}`: $J_C \le -\inf_{x \in C} I_{\min}(x)$ for every closed `C`. -/
theorem minRateFunction_upperLDP_of_tight_weaklyMaxitive {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal}
    (hJ : IsWeaklyMaxitiveConcentration J) (htight : IsTightConcentration J) {C : Set E}
    (hC : IsClosed C) :
    J C ≤ -((⨅ x ∈ C, minRateFunction J x : ℝ≥0∞) : EReal) := by
  by_contra! hlt
  obtain ⟨r, hrI, hrC⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  refine hrC.not_ge ?_
  rcases le_or_gt 0 r with hr0 | hrn
  · exact (hJ.le_zero hC.measurableSet).trans (EReal.coe_nonneg.2 hr0)
  · obtain ⟨K, hK, hKc⟩ := isTightConcentration_iff_real.1 htight (-r)
    have hKc_le : J Kᶜ ≤ (r : EReal) := by simpa [EReal.coe_neg] using hKc.le
    have hexU : ∀ x : C, ∃ U : Set E, IsOpen U ∧ x.1 ∈ U ∧ J U ≤ (r : EReal) := fun x ↦ by
      have hxI : -((minRateFunction J x.1 : EReal)) < (r : EReal) :=
        lt_of_le_of_lt (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (biInf_le (f := minRateFunction J) x.2))) hrI
      rw [neg_coe_minRateFunction_eq_biInf_isOpen hJ.toIsConcentration x.1, iInf_lt_iff] at hxI
      obtain ⟨U, hxI⟩ := hxI
      rw [iInf_lt_iff] at hxI
      obtain ⟨⟨hUo, hxU⟩, hJU⟩ := hxI
      exact ⟨U, hUo, hxU, hJU.le⟩
    choose U hUo hxU hJU using hexU
    have hKC_cov : K ∩ C ⊆ ⋃ x : C, U x := fun y hy ↦
      Set.mem_iUnion.2 ⟨⟨y, hy.2⟩, hxU ⟨y, hy.2⟩⟩
    obtain ⟨s, hs⟩ := (hK.inter_right hC).elim_finite_subcover U hUo hKC_cov
    classical
    let idx : Finset (Option C) := insert none (s.image some)
    let V : Option C → Set E := Option.elim' Kᶜ U
    have hVo : ∀ o ∈ idx, IsOpen (V o) := fun o _ ↦ by
      cases o with
      | none => exact hK.isClosed.isOpen_compl
      | some x => exact hUo x
    have hC_cov : C ⊆ ⋃ o ∈ idx, V o := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.1 (hs ⟨hyK, hy⟩)
        exact Set.mem_iUnion₂.2 ⟨some x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxs),
          hyU⟩
      · exact Set.mem_iUnion₂.2 ⟨none, Finset.mem_insert_self _ _, hyK⟩
    refine (hJ.map_closed_le_finset_sup_open hC idx hVo hC_cov).trans (Finset.sup_le fun o _ ↦ ?_)
    cases o with
    | none => exact hKc_le
    | some x => exact hJU x

/-- **Upper Laplace bound for tight weakly maxitive concentrations**: under the hypotheses of
Bryc's proposition, `minRateFunction J` satisfies `\eqref{eq:UpperLP}` for all $f \in U(E)$. -/
theorem minRateFunction_upperLP_of_tight_weaklyMaxitive {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal}
    (hJ : IsWeaklyMaxitiveConcentration J) (htight : IsTightConcentration J)
    {f : BorelBotFun E} (hf : f.IsUSC) :
    convexIntegral J f ≤ ⨆ x : E, (f x - (minRateFunction J x : EReal)) :=
  (duality_upper_iff hJ.toIsConcentration (minRateFunction J)).1
    (fun _ hC ↦ minRateFunction_upperLDP_of_tight_weaklyMaxitive hJ htight hC) f hf

/-- **Bryc's Proposition**: on a Hausdorff space with
`[OpensMeasurableSpace E]`, if `J` is tight and weakly maxitive, then `minRateFunction J`
simultaneously satisfies `\eqref{eq:LowerLDP}`, `\eqref{eq:LowerLP}`, `\eqref{eq:UpperLDP}`, and
`\eqref{eq:UpperLP}`. -/
theorem minRateFunction_bounds_of_tight_weaklyMaxitive {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal}
    (hJ : IsWeaklyMaxitiveConcentration J) (htight : IsTightConcentration J) :
    (∀ O : Set E, IsOpen O → -((⨅ x ∈ O, minRateFunction J x : ℝ≥0∞) : EReal) ≤ J O) ∧
      (∀ f : BorelBotFun E, f.IsLSC →
        (⨆ x : E, (f x - (minRateFunction J x : EReal))) ≤ convexIntegral J f) ∧
      (∀ C : Set E, IsClosed C → J C ≤ -((⨅ x ∈ C, minRateFunction J x : ℝ≥0∞) : EReal)) ∧
      (∀ f : BorelBotFun E, f.IsUSC →
        convexIntegral J f ≤ ⨆ x : E, (f x - (minRateFunction J x : EReal))) :=
  ⟨fun _ hO ↦ minRateFunction_lowerLDP hJ.toIsConcentration hO,
    fun _ hf ↦ minRateFunction_lowerLP hJ.toIsConcentration hf,
    fun _ hC ↦ minRateFunction_upperLDP_of_tight_weaklyMaxitive hJ htight hC,
    fun _ hf ↦ minRateFunction_upperLP_of_tight_weaklyMaxitive hJ htight hf⟩

/-- On a Hausdorff space with `[OpensMeasurableSpace E]`, tightness of a concentration `J` implies
that `minRateFunction J` is a good rate function (`TauCeti.Probability.IsGoodRateFunction`). -/
theorem isGoodRateFunction_minRateFunction {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {J : Set E → EReal} (hJ : IsConcentration J)
    (htight : IsTightConcentration J) :
    TauCeti.Probability.IsGoodRateFunction (minRateFunction J) where
  lowerSemicontinuous := lowerSemicontinuous_minRateFunction J
  isCompact_sublevel α hα := by
    lift α to ℝ≥0 using hα
    obtain ⟨K, hK, hKc⟩ := isTightConcentration_iff_real.1 htight (α : ℝ)
    have hlt : -((⨅ x ∈ Kᶜ, minRateFunction J x : ℝ≥0∞) : EReal) < -((α : ℝ) : EReal) :=
      lt_of_le_of_lt (minRateFunction_lowerLDP hJ hK.isClosed.isOpen_compl) hKc
    have hgt : ((α : ℝ≥0) : ℝ≥0∞) < ⨅ x ∈ Kᶜ, minRateFunction J x := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_nnreal_eq_coe_real]
      exact EReal.neg_lt_neg_iff.1 hlt
    refine hK.of_isClosed_subset ((lowerSemicontinuous_minRateFunction J).isClosed_preimage α)
      fun x hx ↦ ?_
    by_contra hxK
    exact (hgt.trans_le (biInf_le (f := minRateFunction J) hxK)).not_ge hx

end DualityAndRateFunction

end Papers.arxiv_2207_05982

end
