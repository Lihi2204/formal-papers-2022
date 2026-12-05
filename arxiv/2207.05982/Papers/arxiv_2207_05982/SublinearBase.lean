module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v1),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Borel Nonnegative Functions, Sublinear Expectations, and Principle of the Largest Term

This module develops the foundational objects and asymptotic logarithmic inequalities for
Section 5 of José M. Zapata, *"On the representation of weakly maxitive monetary risk measures
and their rate functions"* (`arXiv:2207.05982v1`):

1. **Borel nonnegative function space `BorelNNRealFun E`** ($B_+(E)$): bundled Borel measurable
   maps $f \colon E \to [0, \infty)$ equipped with their `ℝ≥0`-cone (`AddCommMonoid`,
   `Module ℝ≥0`) and `OrderBot` / `DistribLattice` structures, together with constant maps
   (`BorelNNRealFun.const`), measurable set indicators (`BorelNNRealFun.indicatorOne`), and
   extended-real exponentials (`BorelNNRealFun.ofERealExp`).
2. **Borel sublinear expectations and capacities**: the predicate
   `IsBorelSublinearExpectation` characterizing functionals
   $\mathcal{E} \colon B_+(E) \to [0, \infty]$ satisfying constant preservation, monotonicity,
   subadditivity, and positive homogeneity, together with the associated capacity
   `sublinearCapacity` ($\mu(A) = \mathcal{E}(1_A)$ on measurable sets).
3. **Credal / robust upper expectations**: `credalBorelExpectation`
   ($\mathcal{E}(f) = \sup_{Q \in \mathcal{P}} \mathbb{E}_Q[f(X)]$) for a nonempty family of
   probability measures $\mathcal{P}$ and a measurable random variable $X \colon \Omega \to E$,
   along with the single-measure specialization `probBorelExpectation`.
4. **Principle of the largest term**: upper-limit (`limsup_inv_nat_mul_log_sum_le`,
   `limsup_inv_nat_mul_log_fin_sum_le`) and mixed lower/upper-limit
   (`liminf_inv_nat_mul_log_add_sum_le`, `liminf_inv_nat_mul_log_fin_sum_le`) logarithmic
   asymptotics of finite `ℝ≥0∞` sums at scale $1/n$.

## Main declarations

- `Papers.arxiv_2207_05982.BorelNNRealFun`: bundled measurable functions `E → ℝ≥0` ($B_+(E)$),
  with `BorelNNRealFun.const`, `BorelNNRealFun.indicatorOne`, and `BorelNNRealFun.ofERealExp`.
- `Papers.arxiv_2207_05982.IsBorelSublinearExpectation`,
  `Papers.arxiv_2207_05982.isBorelSublinearExpectation_def`,
  `Papers.arxiv_2207_05982.isBorelSublinearExpectation_iff`: Borel sublinear expectations on
  $B_+(E)$.
- `Papers.arxiv_2207_05982.sublinearCapacity`, `Papers.arxiv_2207_05982.sublinearCapacity_def`,
  `Papers.arxiv_2207_05982.sublinearCapacity_of_measurableSet`: capacity
  $\mu(A) = \mathcal{E}(1_A)$ associated with $\mathcal{E}$.
- `Papers.arxiv_2207_05982.credalBorelExpectation`,
  `Papers.arxiv_2207_05982.isBorelSublinearExpectation_credalBorelExpectation`,
  `Papers.arxiv_2207_05982.probBorelExpectation`,
  `Papers.arxiv_2207_05982.isBorelSublinearExpectation_probBorelExpectation`: credal upper
  expectation and singleton probability-measure expectation.
- `Papers.arxiv_2207_05982.liminf_sup_le_liminf_sup_limsup`,
  `Papers.arxiv_2207_05982.limsup_inv_nat_mul_log_sum_le`,
  `Papers.arxiv_2207_05982.limsup_inv_nat_mul_log_fin_sum_le`,
  `Papers.arxiv_2207_05982.liminf_inv_nat_mul_log_add_sum_le`,
  `Papers.arxiv_2207_05982.liminf_inv_nat_mul_log_fin_sum_le`: principle of the largest term for
  both `limsup` and `liminf`.

## Source correspondence

- Section 5 (`\label{sec:LDsublinearExp}`, lines 928–935 & 994 of `submissionJMAA.tex`):
  `BorelNNRealFun`, `IsBorelSublinearExpectation`, `sublinearCapacity`.
- Section 5, credal example (lines 937–945 of `submissionJMAA.tex`):
  `credalBorelExpectation`, `isBorelSublinearExpectation_credalBorelExpectation`,
  `probBorelExpectation`, `isBorelSublinearExpectation_probBorelExpectation`.
- Section 5, Lemma `\label{lem:largestTerm}` (`\eqref{eq:largestTermUp}` and
  `\eqref{eq:largestTermLow}`, lines 959–967 of `submissionJMAA.tex`):
  `limsup_inv_nat_mul_log_sum_le`, `limsup_inv_nat_mul_log_fin_sum_le`,
  `liminf_inv_nat_mul_log_add_sum_le`, `liminf_inv_nat_mul_log_fin_sum_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_05982

open MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Borel Nonnegative Function Space `BorelNNRealFun E` ($B_+(E)$) -/

/-- The space $B_+(E)$ of Borel measurable nonnegative functions $f \colon E \to [0, \infty)$ on a
measurable space `E`. -/
@[ext]
structure BorelNNRealFun (E : Type*) [MeasurableSpace E] where
  /-- Underlying nonnegative function `E → ℝ≥0`. -/
  toFun : E → ℝ≥0
  /-- Measurability of `toFun`. -/
  measurable' : Measurable toFun

namespace BorelNNRealFun

section Basic

variable {E : Type*} [MeasurableSpace E]

/-- Coercion of a bundled Borel nonnegative function to an ordinary function `E → ℝ≥0`. -/
instance instFunLike : FunLike (BorelNNRealFun E) E ℝ≥0 where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem toFun_eq_coe (f : BorelNNRealFun E) : f.toFun = ⇑f := by rfl

@[simp, grind =]
theorem coe_mk (f : E → ℝ≥0) (hf : Measurable f) : ⇑(⟨f, hf⟩ : BorelNNRealFun E) = f := by rfl

/-- Pointwise extensionality for `BorelNNRealFun E`. -/
@[ext]
theorem ext_iff_apply {f g : BorelNNRealFun E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `f : BorelNNRealFun E` is measurable as a map `E → ℝ≥0`. -/
@[fun_prop]
protected theorem measurable (f : BorelNNRealFun E) : Measurable (f : E → ℝ≥0) :=
  f.measurable'

/-- Every `f : BorelNNRealFun E` is measurable when coerced into `ℝ≥0∞`. -/
@[fun_prop]
protected theorem measurable_coe_ennreal (f : BorelNNRealFun E) :
    Measurable (fun x ↦ (f x : ℝ≥0∞)) := by
  have hf := f.measurable
  fun_prop

/-! #### Algebraic and Lattice Structures -/

/-- The identically zero Borel nonnegative function. -/
instance instZero : Zero (BorelNNRealFun E) where
  zero := ⟨0, measurable_const⟩

/-- Pointwise addition of Borel nonnegative functions. -/
instance instAdd : Add (BorelNNRealFun E) where
  add f g := ⟨fun x ↦ f x + g x, f.measurable.add g.measurable⟩

/-- Pointwise scalar multiplication by `ℝ≥0` on `BorelNNRealFun E`. -/
instance instSMulNNReal : SMul ℝ≥0 (BorelNNRealFun E) where
  smul a f := ⟨fun x ↦ a • f x, f.measurable.const_smul a⟩

/-- Pointwise scalar multiplication by `ℕ` on `BorelNNRealFun E`. -/
instance instSMulNat : SMul ℕ (BorelNNRealFun E) where
  smul n f := ⟨fun x ↦ n • f x, f.measurable.const_smul n⟩

@[simp, grind =]
theorem coe_zero : ⇑(0 : BorelNNRealFun E) = 0 := by rfl

@[simp, grind =]
theorem zero_apply (x : E) : (0 : BorelNNRealFun E) x = 0 := by rfl

@[simp, grind =]
theorem coe_add (f g : BorelNNRealFun E) : ⇑(f + g) = ⇑f + ⇑g := by rfl

@[simp, grind =]
theorem add_apply (f g : BorelNNRealFun E) (x : E) : (f + g) x = f x + g x := by rfl

@[simp, grind =]
theorem coe_smul (a : ℝ≥0) (f : BorelNNRealFun E) : ⇑(a • f) = a • ⇑f := by rfl

@[simp, grind =]
theorem smul_apply (a : ℝ≥0) (f : BorelNNRealFun E) (x : E) : (a • f) x = a * f x := by rfl

/-- Coercion of `ℕ`-scalar multiplication on `BorelNNRealFun E`. -/
theorem coe_nsmul (n : ℕ) (f : BorelNNRealFun E) : ⇑(n • f) = n • ⇑f := by rfl

/-- Pointwise evaluation of `ℕ`-scalar multiplication on `BorelNNRealFun E`. -/
theorem nsmul_apply (n : ℕ) (f : BorelNNRealFun E) (x : E) : (n • f) x = n • f x := by rfl

/-- `BorelNNRealFun E` forms a commutative additive monoid under pointwise addition. -/
instance instAddCommMonoid : AddCommMonoid (BorelNNRealFun E) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ ↦ rfl

/-- `BorelNNRealFun E` is an `ℝ≥0`-module (convex cone) under pointwise operations. -/
instance instModuleNNReal : Module ℝ≥0 (BorelNNRealFun E) where
  one_smul f := ext_iff_apply fun x ↦ one_mul (f x)
  mul_smul a b f := ext_iff_apply fun x ↦ mul_assoc a b (f x)
  smul_zero a := ext_iff_apply fun _ ↦ mul_zero a
  smul_add a f g := ext_iff_apply fun x ↦ mul_add a (f x) (g x)
  add_smul a b f := ext_iff_apply fun x ↦ add_mul a b (f x)
  zero_smul f := ext_iff_apply fun x ↦ zero_mul (f x)

/-- Pointwise partial order `f ≤ g ↔ ∀ x, f x ≤ g x` on `BorelNNRealFun E`. -/
instance instPartialOrder : PartialOrder (BorelNNRealFun E) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

/-- Pointwise characterization of the partial order on `BorelNNRealFun E`. -/
theorem le_def {f g : BorelNNRealFun E} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Iff.rfl

/-- `0` is the bottom element of `BorelNNRealFun E`. -/
instance instOrderBot : OrderBot (BorelNNRealFun E) where
  bot := 0
  bot_le _ _ := zero_le

@[simp, grind =]
theorem bot_eq_zero : (⊥ : BorelNNRealFun E) = 0 := by rfl

/-- `BorelNNRealFun E` is a distributive lattice under pointwise supremum and infimum. -/
instance instDistribLattice : DistribLattice (BorelNNRealFun E) where
  sup f g := ⟨fun x ↦ f x ⊔ g x, f.measurable.sup g.measurable⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf f g := ⟨fun x ↦ f x ⊓ g x, f.measurable.inf g.measurable⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  le_sup_inf _ _ _ _ := le_sup_inf

@[simp, grind =]
theorem coe_sup (f g : BorelNNRealFun E) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := by rfl

@[simp, grind =]
theorem sup_apply (f g : BorelNNRealFun E) (x : E) : (f ⊔ g) x = f x ⊔ g x := by rfl

@[simp, grind =]
theorem coe_inf (f g : BorelNNRealFun E) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := by rfl

@[simp, grind =]
theorem inf_apply (f g : BorelNNRealFun E) (x : E) : (f ⊓ g) x = f x ⊓ g x := by rfl

/-- Coercion of a finite sum in `BorelNNRealFun E` to a finite sum of functions `E → ℝ≥0`. -/
theorem coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → BorelNNRealFun E) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih => rw [Finset.sum_insert hat, coe_add, ih, Finset.sum_insert hat]

@[simp, grind =]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → BorelNNRealFun E) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  rw [coe_finset_sum, Finset.sum_apply]

@[simp, grind =]
theorem finset_sup_apply {ι : Type*} (s : Finset ι) (f : ι → BorelNNRealFun E) (x : E) :
    (s.sup f) x = s.sup (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t _ ih => simp [ih]

/-- Pointwise domination of a finite supremum in `BorelNNRealFun E` by the corresponding finite
sum. -/
theorem finset_sup_le_sum {ι : Type*} (s : Finset ι) (f : ι → BorelNNRealFun E) :
    s.sup f ≤ ∑ i ∈ s, f i := by
  intro x
  rw [finset_sup_apply, finset_sum_apply]
  exact Finset.sup_le fun i hi ↦ Finset.single_le_sum (f := fun j ↦ f j x) (fun _ _ ↦ zero_le) hi

end Basic

/-! #### Constructors: `const`, `indicatorOne`, `ofERealExp` -/

section Constructors

/-- Constant Borel nonnegative function with value `c : ℝ≥0` on `E`. -/
def const (E : Type*) [MeasurableSpace E] (c : ℝ≥0) : BorelNNRealFun E where
  toFun := Function.const E c
  measurable' := measurable_const

/-- Definitional unfolding of `BorelNNRealFun.const`. -/
theorem const_def (E : Type*) [MeasurableSpace E] (c : ℝ≥0) :
    const E c = ⟨Function.const E c, measurable_const⟩ := by rfl

section ConstAPI

variable {E : Type*} [MeasurableSpace E]

@[simp, grind =]
theorem coe_const (c : ℝ≥0) : ⇑(const E c) = Function.const E c := by rfl

@[simp, grind =]
theorem const_apply (c : ℝ≥0) (x : E) : const E c x = c := by rfl

@[simp, grind =]
theorem const_zero : const E 0 = 0 := by rfl

@[simp, grind =]
theorem const_add (c₁ c₂ : ℝ≥0) : const E (c₁ + c₂) = const E c₁ + const E c₂ := by rfl

@[simp, grind =]
theorem smul_const (a c : ℝ≥0) : a • const E c = const E (a * c) := by rfl

/-- `BorelNNRealFun.const E` is monotone in its constant value. -/
theorem const_mono : Monotone (const E) :=
  fun _ _ h _ ↦ h

end ConstAPI

/-- Measurable indicator function $1_A \in B_+(E)$ taking value `1` on `A` and `0` on `Aᶜ`. -/
noncomputable def indicatorOne (E : Type*) [MeasurableSpace E] (A : Set E)
    (hA : MeasurableSet A) : BorelNNRealFun E where
  toFun := A.indicator 1
  measurable' := measurable_const.indicator hA

/-- Definitional unfolding of `BorelNNRealFun.indicatorOne`. -/
theorem indicatorOne_def (E : Type*) [MeasurableSpace E] (A : Set E) (hA : MeasurableSet A) :
    indicatorOne E A hA = ⟨A.indicator 1, measurable_const.indicator hA⟩ := by rfl

section IndicatorAPI

variable {E : Type*} [MeasurableSpace E]

/-- Coercion of `BorelNNRealFun.indicatorOne` to `A.indicator 1`. -/
theorem coe_indicatorOne (A : Set E) (hA : MeasurableSet A) :
    ⇑(indicatorOne E A hA) = A.indicator 1 := by rfl

@[simp, grind =]
theorem indicatorOne_apply (A : Set E) (hA : MeasurableSet A) (x : E) :
    indicatorOne E A hA x = A.indicator 1 x := by rfl

/-- `indicatorOne E A hA` takes value `1` on `A`. -/
theorem indicatorOne_apply_of_mem {A : Set E} (hA : MeasurableSet A) {x : E} (hx : x ∈ A) :
    indicatorOne E A hA x = 1 :=
  Set.indicator_of_mem hx 1

/-- `indicatorOne E A hA` takes value `0` outside `A`. -/
theorem indicatorOne_apply_of_notMem {A : Set E} (hA : MeasurableSet A) {x : E} (hx : x ∉ A) :
    indicatorOne E A hA x = 0 :=
  Set.indicator_of_notMem hx 1

/-- Coercion of `indicatorOne E A hA x` into `ℝ≥0∞` agrees with `A.indicator 1 x`. -/
theorem coe_ennreal_indicatorOne_apply (A : Set E) (hA : MeasurableSet A) (x : E) :
    ((indicatorOne E A hA x : ℝ≥0) : ℝ≥0∞) = A.indicator 1 x := by
  by_cases hx : x ∈ A <;> simp [hx]

@[simp, grind =]
theorem indicatorOne_empty (h : MeasurableSet (∅ : Set E)) :
    indicatorOne E ∅ h = 0 := by
  ext x; simp

@[simp, grind =]
theorem indicatorOne_univ (h : MeasurableSet (Set.univ : Set E)) :
    indicatorOne E Set.univ h = const E 1 := by
  ext x; simp

@[simp]
theorem indicatorOne_le_const_one (A : Set E) (hA : MeasurableSet A) :
    indicatorOne E A hA ≤ const E 1 := by
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

/-- `indicatorOne E A hA ≤ indicatorOne E B hB` holds if and only if `A ⊆ B`. -/
@[simp, grind =]
theorem indicatorOne_mono {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    indicatorOne E A hA ≤ indicatorOne E B hB ↔ A ⊆ B := by
  constructor
  · intro h x hxA
    by_contra hxB
    have hx := h x
    simp [hxA, hxB] at hx
  · intro hAB x
    by_cases hxA : x ∈ A
    · simp [hxA, hAB hxA]
    · simp [hxA]

/-- Subadditivity of measurable indicators: $1_{A \cup B} \le 1_A + 1_B$. -/
theorem indicatorOne_union_le_add (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : MeasurableSet (A ∪ B)) :
    indicatorOne E (A ∪ B) hAB ≤ indicatorOne E A hA + indicatorOne E B hB := by
  intro x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

@[simp, grind =]
theorem indicatorOne_union_eq_sup (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : MeasurableSet (A ∪ B)) :
    indicatorOne E (A ∪ B) hAB = indicatorOne E A hA ⊔ indicatorOne E B hB := by
  ext x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

end IndicatorAPI

/-- Bundled exponential `x ↦ (EReal.exp (g x)).toNNReal` in `BorelNNRealFun E` for any measurable
function `g : E → EReal` taking values in `[-∞, ∞)` (`∀ x, g x ≠ ⊤`). -/
noncomputable def ofERealExp (E : Type*) [MeasurableSpace E] (g : E → EReal) (hg : Measurable g)
    (htop : ∀ x, g x ≠ ⊤) : BorelNNRealFun E where
  toFun x :=
    (⟨EReal.exp (g x), EReal.exp_eq_top_iff.not.mpr (htop x)⟩ : {y : ℝ≥0∞ // y ≠ ⊤}).1.toNNReal
  measurable' := by
    change Measurable fun x ↦ (EReal.exp (g x)).toNNReal
    fun_prop

/-- Definitional unfolding of `BorelNNRealFun.ofERealExp`. -/
theorem ofERealExp_def (E : Type*) [MeasurableSpace E] (g : E → EReal) (hg : Measurable g)
    (htop : ∀ x, g x ≠ ⊤) :
    ofERealExp E g hg htop = ⟨fun x ↦ (EReal.exp (g x)).toNNReal, by fun_prop⟩ := by rfl

section OfERealExpAPI

variable {E : Type*} [MeasurableSpace E]

@[grind =]
theorem ofERealExp_apply (g : E → EReal) (hg : Measurable g) (htop : ∀ x, g x ≠ ⊤) (x : E) :
    ofERealExp E g hg htop x = (EReal.exp (g x)).toNNReal := by rfl

/-- Coercing `ofERealExp E g hg htop x` to `ℝ≥0∞` recovers `EReal.exp (g x)` because `g x ≠ ⊤`
ensures `EReal.exp (g x) ≠ ⊤`. -/
@[simp, grind =]
theorem coe_ofERealExp_apply (g : E → EReal) (hg : Measurable g) (htop : ∀ x, g x ≠ ⊤) (x : E) :
    ((ofERealExp E g hg htop x : ℝ≥0) : ℝ≥0∞) = EReal.exp (g x) :=
  ENNReal.coe_toNNReal (EReal.exp_eq_top_iff.not.mpr (htop x))

@[simp, grind =]
theorem ofERealExp_congr {g₁ g₂ : E → EReal} {hg₁ : Measurable g₁} {hg₂ : Measurable g₂}
    {htop₁ : ∀ x, g₁ x ≠ ⊤} {htop₂ : ∀ x, g₂ x ≠ ⊤} :
    ofERealExp E g₁ hg₁ htop₁ = ofERealExp E g₂ hg₂ htop₂ ↔ g₁ = g₂ := by
  constructor
  · intro h
    ext x
    have hx : ((ofERealExp E g₁ hg₁ htop₁ x : ℝ≥0) : ℝ≥0∞) =
        ((ofERealExp E g₂ hg₂ htop₂ x : ℝ≥0) : ℝ≥0∞) := by rw [h]
    simpa only [coe_ofERealExp_apply, EReal.log_exp] using congrArg ENNReal.log hx
  · rintro rfl; rfl

/-- Monotonicity of `ofERealExp`: `ofERealExp E g₁ ≤ ofERealExp E g₂` iff `g₁ ≤ g₂` pointwise. -/
@[simp, grind =]
theorem ofERealExp_le_iff {g₁ g₂ : E → EReal} {hg₁ : Measurable g₁} {hg₂ : Measurable g₂}
    {htop₁ : ∀ x, g₁ x ≠ ⊤} {htop₂ : ∀ x, g₂ x ≠ ⊤} :
    ofERealExp E g₁ hg₁ htop₁ ≤ ofERealExp E g₂ hg₂ htop₂ ↔ g₁ ≤ g₂ := by
  constructor
  · intro h x
    have hx : ((ofERealExp E g₁ hg₁ htop₁ x : ℝ≥0) : ℝ≥0∞) ≤
        ((ofERealExp E g₂ hg₂ htop₂ x : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 (h x)
    simpa only [coe_ofERealExp_apply, EReal.exp_le_exp_iff] using hx
  · intro h x
    rw [← ENNReal.coe_le_coe, coe_ofERealExp_apply, coe_ofERealExp_apply]
    exact EReal.exp_monotone (h x)

@[simp, grind =]
theorem ofERealExp_bot (hg : Measurable (fun _ : E ↦ (⊥ : EReal)))
    (htop : E → (⊥ : EReal) ≠ ⊤) :
    ofERealExp E (fun _ ↦ ⊥) hg htop = 0 := by
  ext x; simp [ofERealExp_apply]

@[simp, grind =]
theorem ofERealExp_zero (hg : Measurable (fun _ : E ↦ (0 : EReal)))
    (htop : E → (0 : EReal) ≠ ⊤) :
    ofERealExp E (fun _ ↦ 0) hg htop = const E 1 := by
  ext x; simp [ofERealExp_apply]

@[simp, grind =]
theorem ofERealExp_const_coe (r : ℝ) (hg : Measurable (fun _ : E ↦ (r : EReal)))
    (htop : E → (r : EReal) ≠ ⊤) :
    ofERealExp E (fun _ ↦ (r : EReal)) hg htop = const E (Real.toNNReal (Real.exp r)) := by
  refine ext_iff_apply fun x ↦ ENNReal.coe_injective ?_
  rw [coe_ofERealExp_apply, const_apply, EReal.exp_coe, ENNReal.ofReal]

/-- Pointwise evaluation of `ofERealExp` on a coerced real-valued function `f : E → ℝ`. -/
theorem ofERealExp_coe_real_apply (f : E → ℝ) (hg : Measurable (fun x ↦ (f x : EReal)))
    (htop : ∀ x, (f x : EReal) ≠ ⊤) (x : E) :
    ofERealExp E (fun y ↦ (f y : EReal)) hg htop x = Real.toNNReal (Real.exp (f x)) := by
  apply ENNReal.coe_injective
  rw [coe_ofERealExp_apply, EReal.exp_coe, ENNReal.ofReal]

/-- Translating `g` by a real constant `c : ℝ` scales `ofERealExp` by
`Real.toNNReal (Real.exp c)`. -/
@[simp, grind =]
theorem ofERealExp_add_coe (g : E → EReal) (c : ℝ) (hg : Measurable g) (htop : ∀ x, g x ≠ ⊤)
    (hgc : Measurable (fun x ↦ g x + (c : EReal)))
    (htopc : ∀ x, g x + (c : EReal) ≠ ⊤) :
    ofERealExp E (fun x ↦ g x + (c : EReal)) hgc htopc =
      Real.toNNReal (Real.exp c) • ofERealExp E g hg htop := by
  refine ext_iff_apply fun x ↦ ENNReal.coe_injective ?_
  rw [smul_apply, ENNReal.coe_mul, coe_ofERealExp_apply, coe_ofERealExp_apply, EReal.exp_add,
    EReal.exp_coe, mul_comm, ENNReal.ofReal]

/-- Exponential of $-\infty \cdot 1_{A^c}$ (represented as `Aᶜ.indicator (fun _ ↦ ⊥)`) equals the
measurable indicator `indicatorOne E A hA`. -/
@[simp, grind =]
theorem ofERealExp_compl_indicator_bot {A : Set E} (hA : MeasurableSet A)
    (hg : Measurable (Aᶜ.indicator (fun _ : E ↦ (⊥ : EReal))))
    (htop : ∀ x, Aᶜ.indicator (fun _ : E ↦ (⊥ : EReal)) x ≠ ⊤) :
    ofERealExp E (Aᶜ.indicator (fun _ ↦ ⊥)) hg htop = indicatorOne E A hA := by
  ext x
  by_cases hx : x ∈ A <;> simp [ofERealExp_apply, hx]

/-- For every nonzero `n : ℕ`, scaling $-\infty \cdot 1_{A^c}$ by `n` leaves its exponential equal
to `indicatorOne E A hA`. -/
@[simp, grind =]
theorem ofERealExp_nat_mul_compl_indicator_bot {n : ℕ} (hn : n ≠ 0) {A : Set E}
    (hA : MeasurableSet A)
    (hg : Measurable (fun x : E ↦ (n : EReal) * Aᶜ.indicator (fun _ : E ↦ (⊥ : EReal)) x))
    (htop : ∀ x : E, (n : EReal) * Aᶜ.indicator (fun _ : E ↦ (⊥ : EReal)) x ≠ ⊤) :
    ofERealExp E (fun x ↦ (n : EReal) * Aᶜ.indicator (fun _ ↦ ⊥) x) hg htop =
      indicatorOne E A hA := by
  have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast Nat.pos_of_ne_zero hn
  ext x
  by_cases hx : x ∈ A
  · simp [ofERealExp_apply, hx]
  · simp [ofERealExp_apply, hx, EReal.mul_bot_of_pos hn_pos]

/-- Scaling a real measurable indicator `A.indicator (fun _ ↦ c)` by `n : ℕ` inside `ofERealExp`
evaluates to `Real.toNNReal (Real.exp (n * c))` on `A` and `1` on `Aᶜ`. -/
theorem ofERealExp_nat_mul_indicator_coe_apply (n : ℕ) (c : ℝ) {A : Set E}
    (hg : Measurable (fun x : E ↦ (n : EReal) * (A.indicator (fun _ ↦ c) x : EReal)))
    (htop : ∀ x : E, (n : EReal) * (A.indicator (fun _ ↦ c) x : EReal) ≠ ⊤) (x : E) :
    ofERealExp E (fun y ↦ (n : EReal) * (A.indicator (fun _ ↦ c) y : EReal)) hg htop x =
      @ite ℝ≥0 (x ∈ A) (Classical.propDecidable _) (Real.toNNReal (Real.exp (n * c))) 1 := by
  classical
  apply ENNReal.coe_injective
  rw [coe_ofERealExp_apply]
  by_cases hx : x ∈ A
  · simp [hx, ← EReal.coe_natCast, ← EReal.coe_mul, ENNReal.ofReal]
  · simp [hx]

/-- `ofERealExp` commutes with binary pointwise suprema. -/
@[simp, grind =]
theorem ofERealExp_sup (g₁ g₂ : E → EReal) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (htop₁ : ∀ x, g₁ x ≠ ⊤) (htop₂ : ∀ x, g₂ x ≠ ⊤)
    (hg : Measurable (fun x ↦ g₁ x ⊔ g₂ x)) (htop : ∀ x, g₁ x ⊔ g₂ x ≠ ⊤) :
    ofERealExp E (fun x ↦ g₁ x ⊔ g₂ x) hg htop =
      ofERealExp E g₁ hg₁ htop₁ ⊔ ofERealExp E g₂ hg₂ htop₂ := by
  refine ext_iff_apply fun x ↦ ENNReal.coe_injective ?_
  rw [sup_apply, coe_ofERealExp_apply, EReal.exp_monotone.map_sup]
  rcases le_total (ofERealExp E g₁ hg₁ htop₁ x) (ofERealExp E g₂ hg₂ htop₂ x) with h | h
  · have hg12 : EReal.exp (g₁ x) ≤ EReal.exp (g₂ x) := by
      simpa only [coe_ofERealExp_apply] using ENNReal.coe_le_coe.2 h
    rw [sup_eq_right.2 h, sup_eq_right.2 hg12, coe_ofERealExp_apply]
  · have hg21 : EReal.exp (g₂ x) ≤ EReal.exp (g₁ x) := by
      simpa only [coe_ofERealExp_apply] using ENNReal.coe_le_coe.2 h
    rw [sup_eq_left.2 h, sup_eq_left.2 hg21, coe_ofERealExp_apply]

/-- `ofERealExp` commutes with arbitrary finite pointwise suprema (including over `∅`). -/
@[simp, grind =]
theorem ofERealExp_finset_sup {ι : Type*} (s : Finset ι) (g : ι → E → EReal)
    (hg : ∀ i, Measurable (g i)) (htop : ∀ i x, g i x ≠ ⊤)
    (hgs : Measurable (fun x ↦ s.sup (fun i ↦ g i x)))
    (htops : ∀ x, s.sup (fun i ↦ g i x) ≠ ⊤) :
    ofERealExp E (fun x ↦ s.sup (fun i ↦ g i x)) hgs htops =
      s.sup (fun i ↦ ofERealExp E (g i) (hg i) (htop i)) := by
  refine ext_iff_apply fun x ↦ ENNReal.coe_injective ?_
  rw [coe_ofERealExp_apply, finset_sup_apply]
  clear hgs htops
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, EReal.exp_monotone.map_sup, ← coe_ofERealExp_apply
      (g a) (hg a) (htop a) x, ih]
    exact (ENNReal.coe_mono.map_sup _ _).symm

end OfERealExpAPI

end Constructors

end BorelNNRealFun

/-! ### 2. Borel Sublinear Expectations and Associated Capacities -/

section SublinearExpectation

variable {E : Type*} [MeasurableSpace E]

/-- A functional `ℰ : BorelNNRealFun E → ℝ≥0∞` on $B_+(E)$ is a *sublinear expectation* if it
preserves nonnegative constants, is monotone, is subadditive, and is positively homogeneous over
`ℝ≥0`. -/
structure IsBorelSublinearExpectation (ℰ : BorelNNRealFun E → ℝ≥0∞) : Prop where
  /-- Constant preservation: $\mathcal{E}(c) = c$ for all $c \ge 0$. -/
  map_const : ∀ c : ℝ≥0, ℰ (BorelNNRealFun.const E c) = (c : ℝ≥0∞)
  /-- Monotonicity: $\mathcal{E}(f) \le \mathcal{E}(g)$ whenever $f \le g$. -/
  mono : Monotone ℰ
  /-- Subadditivity: $\mathcal{E}(f + g) \le \mathcal{E}(f) + \mathcal{E}(g)$. -/
  map_add_le : ∀ f g : BorelNNRealFun E, ℰ (f + g) ≤ ℰ f + ℰ g
  /-- Positive homogeneity: $\mathcal{E}(a f) = a \mathcal{E}(f)$ for all $a \ge 0$. -/
  map_smul : ∀ (a : ℝ≥0) (f : BorelNNRealFun E), ℰ (a • f) = (a : ℝ≥0∞) * ℰ f

/-- Explicit conjunction unfolding of `IsBorelSublinearExpectation`. -/
theorem isBorelSublinearExpectation_def (ℰ : BorelNNRealFun E → ℝ≥0∞) :
    IsBorelSublinearExpectation ℰ ↔
      (∀ c : ℝ≥0, ℰ (BorelNNRealFun.const E c) = (c : ℝ≥0∞)) ∧
        Monotone ℰ ∧
        (∀ f g : BorelNNRealFun E, ℰ (f + g) ≤ ℰ f + ℰ g) ∧
        (∀ (a : ℝ≥0) (f : BorelNNRealFun E), ℰ (a • f) = (a : ℝ≥0∞) * ℰ f) :=
  ⟨fun h ↦ ⟨h.map_const, h.mono, h.map_add_le, h.map_smul⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp, grind =]
theorem isBorelSublinearExpectation_iff {ℰ : BorelNNRealFun E → ℝ≥0∞} :
    IsBorelSublinearExpectation ℰ ↔
      (∀ c : ℝ≥0, ℰ (BorelNNRealFun.const E c) = (c : ℝ≥0∞)) ∧
        Monotone ℰ ∧
        (∀ f g : BorelNNRealFun E, ℰ (f + g) ≤ ℰ f + ℰ g) ∧
        (∀ (a : ℝ≥0) (f : BorelNNRealFun E), ℰ (a • f) = (a : ℝ≥0∞) * ℰ f) :=
  isBorelSublinearExpectation_def ℰ

namespace IsBorelSublinearExpectation

variable {ℰ : BorelNNRealFun E → ℝ≥0∞}

/-- Every Borel sublinear expectation maps `0` to `0`. -/
theorem map_zero (hℰ : IsBorelSublinearExpectation ℰ) : ℰ 0 = 0 := by
  simpa using hℰ.map_const 0

/-- Finite subadditivity of a Borel sublinear expectation over any `s : Finset ι`. -/
theorem map_sum_le {ι : Type*} (hℰ : IsBorelSublinearExpectation ℰ) (s : Finset ι)
    (f : ι → BorelNNRealFun E) :
    ℰ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ℰ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hℰ.map_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (hℰ.map_add_le (f a) _).trans (add_le_add le_rfl ih)

/-- A Borel sublinear expectation of a finite supremum is bounded by the sum of the expectations. -/
theorem map_finset_sup_le {ι : Type*} (hℰ : IsBorelSublinearExpectation ℰ) (s : Finset ι)
    (f : ι → BorelNNRealFun E) :
    ℰ (s.sup f) ≤ ∑ i ∈ s, ℰ (f i) :=
  (hℰ.mono (BorelNNRealFun.finset_sup_le_sum s f)).trans (hℰ.map_sum_le s f)

/-- Any measurable space `E` carrying a Borel sublinear expectation is nonempty, since `const E 0`
and `const E 1` must be distinct to map to `0` and `1`. -/
theorem nonempty (hℰ : IsBorelSublinearExpectation ℰ) : Nonempty E := by
  by_contra! hEmpty
  have hc : BorelNNRealFun.const E 0 = BorelNNRealFun.const E 1 := by
    ext x; exact isEmptyElim x
  have h01 : (0 : ℝ≥0∞) = 1 := by
    calc
      (0 : ℝ≥0∞) = ℰ (BorelNNRealFun.const E 0) := (hℰ.map_const 0).symm
      _ = ℰ (BorelNNRealFun.const E 1) := congrArg ℰ hc
      _ = 1 := by simpa using hℰ.map_const 1
  exact zero_ne_one h01

end IsBorelSublinearExpectation

/-- The capacity $\mu(A) = \mathcal{E}(1_A)$ associated with a functional
`ℰ : BorelNNRealFun E → ℝ≥0∞`, extended by `0` outside measurable sets. -/
noncomputable def sublinearCapacity (ℰ : BorelNNRealFun E → ℝ≥0∞) (A : Set E) : ℝ≥0∞ :=
  @dite _ (MeasurableSet A) (Classical.propDecidable _)
    (fun hA ↦ ℰ (BorelNNRealFun.indicatorOne E A hA)) (fun _ ↦ 0)

/-- Definitional unfolding of `sublinearCapacity`. -/
theorem sublinearCapacity_def (ℰ : BorelNNRealFun E → ℝ≥0∞) (A : Set E) :
    sublinearCapacity ℰ A =
      @dite _ (MeasurableSet A) (Classical.propDecidable _)
        (fun hA ↦ ℰ (BorelNNRealFun.indicatorOne E A hA)) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem sublinearCapacity_of_measurableSet (ℰ : BorelNNRealFun E → ℝ≥0∞) {A : Set E}
    (hA : MeasurableSet A) :
    sublinearCapacity ℰ A = ℰ (BorelNNRealFun.indicatorOne E A hA) := by
  classical
  simp [sublinearCapacity_def, hA]

@[simp, grind =]
theorem sublinearCapacity_of_not_measurableSet (ℰ : BorelNNRealFun E → ℝ≥0∞) {A : Set E}
    (hA : ¬ MeasurableSet A) :
    sublinearCapacity ℰ A = 0 := by
  classical
  simp [sublinearCapacity_def, hA]

/-- The capacity associated with a Borel sublinear expectation vanishes on `∅`. -/
theorem sublinearCapacity_empty {ℰ : BorelNNRealFun E → ℝ≥0∞}
    (hℰ : IsBorelSublinearExpectation ℰ) :
    sublinearCapacity ℰ ∅ = 0 := by
  simp [hℰ.map_zero]

/-- The capacity associated with a Borel sublinear expectation assigns mass `1` to `Set.univ`. -/
theorem sublinearCapacity_univ {ℰ : BorelNNRealFun E → ℝ≥0∞}
    (hℰ : IsBorelSublinearExpectation ℰ) :
    sublinearCapacity ℰ Set.univ = 1 := by
  simpa using hℰ.map_const 1

/-- For every subset `A : Set E`, the capacity associated with a Borel sublinear expectation
satisfies `sublinearCapacity ℰ A ≤ 1`. -/
theorem sublinearCapacity_le_one {ℰ : BorelNNRealFun E → ℝ≥0∞}
    (hℰ : IsBorelSublinearExpectation ℰ) (A : Set E) :
    sublinearCapacity ℰ A ≤ 1 := by
  classical
  by_cases hA : MeasurableSet A
  · rw [sublinearCapacity_of_measurableSet ℰ hA]
    exact (hℰ.mono (BorelNNRealFun.indicatorOne_le_const_one A hA)).trans_eq
      (by simpa using hℰ.map_const 1)
  · simp [hA]

/-- Monotonicity of `sublinearCapacity` for inclusions `A ⊆ B` into a measurable set `B`. -/
theorem sublinearCapacity_mono {ℰ : BorelNNRealFun E → ℝ≥0∞}
    (hℰ : IsBorelSublinearExpectation ℰ) {A B : Set E} (hB : MeasurableSet B) (hAB : A ⊆ B) :
    sublinearCapacity ℰ A ≤ sublinearCapacity ℰ B := by
  classical
  by_cases hA : MeasurableSet A
  · rw [sublinearCapacity_of_measurableSet ℰ hA, sublinearCapacity_of_measurableSet ℰ hB]
    exact hℰ.mono ((BorelNNRealFun.indicatorOne_mono hA hB).2 hAB)
  · simp [hA]

/-- Binary union subadditivity of `sublinearCapacity` on measurable sets `A` and `B`. -/
theorem sublinearCapacity_union_le {ℰ : BorelNNRealFun E → ℝ≥0∞}
    (hℰ : IsBorelSublinearExpectation ℰ) {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    sublinearCapacity ℰ (A ∪ B) ≤ sublinearCapacity ℰ A + sublinearCapacity ℰ B := by
  rw [sublinearCapacity_of_measurableSet ℰ (hA.union hB),
    sublinearCapacity_of_measurableSet ℰ hA, sublinearCapacity_of_measurableSet ℰ hB]
  exact (hℰ.mono (BorelNNRealFun.indicatorOne_union_le_add A B hA hB (hA.union hB))).trans
    (hℰ.map_add_le _ _)

/-- Finite union subadditivity of `sublinearCapacity` on measurable sets. -/
theorem sublinearCapacity_biUnion_finset_le {ι : Type*} {ℰ : BorelNNRealFun E → ℝ≥0∞}
    (hℰ : IsBorelSublinearExpectation ℰ) (s : Finset ι) {A : ι → Set E}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    sublinearCapacity ℰ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, sublinearCapacity ℰ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hℰ.map_zero]
  | insert a t hat ih =>
    have ha : MeasurableSet (A a) := hA a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have htU : MeasurableSet (⋃ i ∈ t, A i) := t.measurableSet_biUnion ht
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (sublinearCapacity_union_le hℰ ha htU).trans (add_le_add le_rfl (ih ht))

end SublinearExpectation

/-! ### 3. Credal / Robust Upper Expectation and Probability Specialization -/

section CredalExpectation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Robust / credal upper Borel expectation
$\mathcal{E}(f) = \sup_{Q \in \mathcal{P}} \mathbb{E}_Q[f(X)]$ associated with a family of
measures `𝓟` on `Ω` and a random variable `X : Ω → E`. -/
noncomputable def credalBorelExpectation (𝓟 : Set (Measure Ω)) (X : Ω → E)
    (f : BorelNNRealFun E) : ℝ≥0∞ :=
  ⨆ Q ∈ 𝓟, ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂Q

/-- Definitional unfolding of `credalBorelExpectation`. -/
theorem credalBorelExpectation_def (𝓟 : Set (Measure Ω)) (X : Ω → E) (f : BorelNNRealFun E) :
    credalBorelExpectation 𝓟 X f = ⨆ Q ∈ 𝓟, ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂Q := by rfl

/-- Borel expectation $\mathcal{E}(f) = \mathbb{E}_P[f(X)]$ under a single measure `P` on `Ω`. -/
noncomputable def probBorelExpectation (P : Measure Ω) (X : Ω → E)
    (f : BorelNNRealFun E) : ℝ≥0∞ :=
  ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P

/-- Definitional unfolding of `probBorelExpectation`. -/
theorem probBorelExpectation_def (P : Measure Ω) (X : Ω → E) (f : BorelNNRealFun E) :
    probBorelExpectation P X f = ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P := by rfl

@[simp, grind =]
theorem credalBorelExpectation_singleton (P : Measure Ω) (X : Ω → E) :
    credalBorelExpectation {P} X = probBorelExpectation P X := by
  ext f
  simp [credalBorelExpectation_def, probBorelExpectation_def]

/-- For a nonempty set `𝓟` of probability measures on `Ω` and a measurable map `X : Ω → E`,
`credalBorelExpectation 𝓟 X` is a Borel sublinear expectation on $B_+(E)$. -/
theorem isBorelSublinearExpectation_credalBorelExpectation {𝓟 : Set (Measure Ω)} {X : Ω → E}
    (hX : Measurable X) (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    IsBorelSublinearExpectation (credalBorelExpectation 𝓟 X) where
  map_const c := by
    rw [credalBorelExpectation_def]
    refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) ?_
    · have : IsProbabilityMeasure Q := h𝓟_prob Q hQ
      simp
    · obtain ⟨Q₀, hQ₀⟩ := h𝓟_ne
      have : IsProbabilityMeasure Q₀ := h𝓟_prob Q₀ hQ₀
      refine le_iSup₂_of_le Q₀ hQ₀ ?_
      simp
  mono f g hfg := by
    rw [credalBorelExpectation_def, credalBorelExpectation_def]
    exact iSup₂_mono fun Q _ ↦ lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (hfg (X ω))
  map_add_le f g := by
    rw [credalBorelExpectation_def]
    refine iSup₂_le fun Q hQ ↦ ?_
    have hmeas : Measurable (fun ω ↦ (f (X ω) : ℝ≥0∞)) := f.measurable_coe_ennreal.comp hX
    calc
      ∫⁻ ω, (((f + g) (X ω) : ℝ≥0) : ℝ≥0∞) ∂Q
        = ∫⁻ ω, ((f (X ω) : ℝ≥0∞) + (g (X ω) : ℝ≥0∞)) ∂Q := by simp
      _ = (∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂Q) + ∫⁻ ω, (g (X ω) : ℝ≥0∞) ∂Q := lintegral_add_left hmeas _
      _ ≤ credalBorelExpectation 𝓟 X f + credalBorelExpectation 𝓟 X g :=
        add_le_add (le_iSup₂ (f := fun Q _ ↦ ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂Q) Q hQ)
          (le_iSup₂ (f := fun Q _ ↦ ∫⁻ ω, (g (X ω) : ℝ≥0∞) ∂Q) Q hQ)
  map_smul a f := by
    simp only [credalBorelExpectation_def, BorelNNRealFun.smul_apply, ENNReal.coe_mul,
      ENNReal.mul_iSup]
    exact iSup_congr fun Q ↦ iSup_congr fun _ ↦
      lintegral_const_mul' (a : ℝ≥0∞) (fun ω ↦ (f (X ω) : ℝ≥0∞)) ENNReal.coe_ne_top

/-- Under a probability measure `P` and a measurable map `X : Ω → E`, `probBorelExpectation P X`
is a Borel sublinear expectation on $B_+(E)$. -/
theorem isBorelSublinearExpectation_probBorelExpectation (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) :
    IsBorelSublinearExpectation (probBorelExpectation P X) := by
  rw [← credalBorelExpectation_singleton]
  exact isBorelSublinearExpectation_credalBorelExpectation hX (Set.singleton_nonempty P)
    (fun Q hQ ↦ Set.mem_singleton_iff.1 hQ ▸ inferInstance)

@[simp, grind =]
theorem probBorelExpectation_indicatorOne (P : Measure Ω) {X : Ω → E} (hX : Measurable X)
    {A : Set E} (hA : MeasurableSet A) :
    probBorelExpectation P X (BorelNNRealFun.indicatorOne E A hA) = P (X ⁻¹' A) := by
  rw [probBorelExpectation_def]
  have hEq : (fun ω ↦ ((BorelNNRealFun.indicatorOne E A hA (X ω) : ℝ≥0) : ℝ≥0∞)) =
      (X ⁻¹' A).indicator 1 := by
    ext ω; by_cases hω : X ω ∈ A <;> simp [hω]
  rw [hEq, lintegral_indicator_one (hA.preimage hX)]

@[simp, grind =]
theorem credalBorelExpectation_indicatorOne (𝓟 : Set (Measure Ω)) {X : Ω → E} (hX : Measurable X)
    {A : Set E} (hA : MeasurableSet A) :
    credalBorelExpectation 𝓟 X (BorelNNRealFun.indicatorOne E A hA) = ⨆ Q ∈ 𝓟, Q (X ⁻¹' A) := by
  simp only [credalBorelExpectation_def, ← probBorelExpectation_def,
    probBorelExpectation_indicatorOne _ hX hA]

/-- On any measurable set `A`, the capacity associated with `probBorelExpectation P X` equals
the pushforward probability `P (X ⁻¹' A)`. -/
theorem sublinearCapacity_probBorelExpectation (P : Measure Ω) {X : Ω → E} (hX : Measurable X)
    {A : Set E} (hA : MeasurableSet A) :
    sublinearCapacity (probBorelExpectation P X) A = P (X ⁻¹' A) := by
  simp [hA, hX]

/-- On any measurable set `A`, the capacity associated with `credalBorelExpectation 𝓟 X` equals
`⨆ Q ∈ 𝓟, Q (X ⁻¹' A)`. -/
theorem sublinearCapacity_credalBorelExpectation (𝓟 : Set (Measure Ω)) {X : Ω → E}
    (hX : Measurable X) {A : Set E} (hA : MeasurableSet A) :
    sublinearCapacity (credalBorelExpectation 𝓟 X) A = ⨆ Q ∈ 𝓟, Q (X ⁻¹' A) := by
  simp [hA, hX]

end CredalExpectation

/-! ### 4. Principle of the Largest Term -/

section LargestTerm

open Filter

/-- In any complete linear order, the `liminf` of a pointwise binary supremum is bounded above by
the supremum of the first sequence's `liminf` and the second sequence's `limsup`. -/
theorem liminf_sup_le_liminf_sup_limsup {α β : Type*} [CompleteLinearOrder β] {l : Filter α}
    (u v : α → β) :
    liminf (fun n ↦ u n ⊔ v n) l ≤ liminf u l ⊔ limsup v l := by
  rw [liminf_eq]
  refine sSup_le fun c hc ↦ le_of_not_gt fun hbc ↦ hbc.not_ge ?_
  have hv : ∀ᶠ n in l, v n < c := eventually_lt_of_limsup_lt (le_sup_right.trans_lt hbc)
  have hu : ∀ᶠ n in l, c ≤ u n :=
    (hc.and hv).mono fun n ⟨huv, hvc⟩ ↦ (le_sup_iff.1 huv).resolve_right hvc.not_ge
  exact (le_liminf_of_le (h := hu)).trans le_sup_left

private lemma liminf_coe_add_of_tendsto_zero {α : Type*} {l : Filter α} {c : α → ℝ}
    (hc : Tendsto c l (𝓝 0)) (u : α → EReal) :
    liminf (fun i ↦ (c i : EReal) + u i) l = liminf u l := by
  have hc_neg : Tendsto (fun i ↦ -c i) l (𝓝 0) := by simpa using hc.neg
  have hneg : (fun i ↦ -((c i : EReal) + u i)) = fun i ↦ ((-c i : ℝ) : EReal) + -u i := by
    ext i
    rw [EReal.neg_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), EReal.coe_neg,
      sub_eq_add_neg]
  have hsup := TauCeti.Probability.limsup_coe_add_of_tendsto_zero hc_neg (fun i ↦ -u i)
  rw [← neg_inj, ← EReal.limsup_neg, ← EReal.limsup_neg]
  exact (congrArg (fun w ↦ limsup w l) hneg).trans hsup

private lemma tendsto_inv_nat_nnreal : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact NNReal.tendsto_coe.1
    (by simpa only [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_zero] using h)

private lemma eventually_inv_nat_nnreal_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ≥0)⁻¹ :=
  (eventually_ge_atTop 1).mono fun n (hn : 1 ≤ n) ↦
    inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)))

/-- Exact equality form of the upper-limit principle of the largest term for arbitrary finite sums
of `ℝ≥0∞`-valued sequences (including `s = ∅`). -/
theorem limsup_inv_nat_mul_log_sum_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i ∈ s, a i n)) atTop =
      s.sup
        (fun i ↦ limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a i n)) atTop) := by
  simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
    TauCeti.Probability.limsup_mul_log_finset_sum tendsto_inv_nat_nnreal
      eventually_inv_nat_nnreal_pos s a

/-- **Principle of the largest term (`limsup`, `Finset` form)**: for any finite index set `s` and
`ℝ≥0∞`-valued sequences `a i`, the scaled logarithmic upper limit of `∑ i ∈ s, a i n` is at most
the supremum over `i ∈ s` of the individual upper limits. -/
theorem limsup_inv_nat_mul_log_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i ∈ s, a i n)) atTop ≤
      s.sup
        (fun i ↦ limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a i n)) atTop) :=
  (limsup_inv_nat_mul_log_sum_eq s a).le

/-- **Principle of the largest term (`limsup`, `Fin N` form)**: for `N` sequences
`a : Fin N → ℕ → ℝ≥0∞`, the scaled logarithmic upper limit of `∑ i : Fin N, a i n` is bounded
above by the supremum of the individual upper limits. -/
theorem limsup_inv_nat_mul_log_fin_sum_le (N : ℕ) (a : Fin N → ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i : Fin N, a i n)) atTop ≤
      Finset.univ.sup (fun i : Fin N ↦
        limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a i n)) atTop) :=
  limsup_inv_nat_mul_log_sum_le Finset.univ a

/-- **Principle of the largest term (`liminf`, `Finset` form)**: for any `ℝ≥0∞`-valued sequence
`a₁` and finite family `(a i)_{i ∈ s}`, the scaled logarithmic lower limit of
`a₁ n + ∑ i ∈ s, a i n` is bounded above by the supremum of the lower limit for `a₁` and the
upper limits for `a i` (`i ∈ s`). -/
theorem liminf_inv_nat_mul_log_add_sum_le {ι : Type*} (a₁ : ℕ → ℝ≥0∞) (s : Finset ι)
    (a : ι → ℕ → ℝ≥0∞) :
    liminf
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n + ∑ i ∈ s, a i n))
        atTop ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n)) atTop ⊔
        s.sup
          (fun i ↦
            limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a i n)) atTop) := by
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using hinv.mul_const (Real.log 2)
  have hpt : ∀ n : ℕ,
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n + ∑ i ∈ s, a i n) ≤
        (((n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) +
          ((((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n) ⊔
            (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i ∈ s, a i n)) := fun n ↦ by
    have h :=
      TauCeti.Probability.mul_log_add_le_coe_add_max ((n : ℝ≥0)⁻¹) (a₁ n) (∑ i ∈ s, a i n)
    have hcoe : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [hcoe] at h
    exact h
  calc
    liminf
        (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n + ∑ i ∈ s, a i n))
        atTop
      ≤ liminf
          (fun n : ℕ ↦ (((n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) +
            ((((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n) ⊔
              (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i ∈ s, a i n)))
          atTop := liminf_le_liminf (Eventually.of_forall hpt)
    _ = liminf
          (fun n : ℕ ↦
            (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n) ⊔
              (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i ∈ s, a i n))
          atTop := liminf_coe_add_of_tendsto_zero hc _
    _ ≤ liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n)) atTop ⊔
          limsup
            (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i ∈ s, a i n))
            atTop := liminf_sup_le_liminf_sup_limsup _ _
    _ ≤ liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a₁ n)) atTop ⊔
          s.sup
            (fun i ↦
              limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a i n)) atTop) :=
        sup_le_sup_left (limsup_inv_nat_mul_log_sum_le s a) _

/-- **Principle of the largest term (`liminf`, `Fin (N + 1)` form)**: for `N + 1` sequences
`a : Fin (N + 1) → ℕ → ℝ≥0∞`, the scaled logarithmic lower limit of `∑ i : Fin (N + 1), a i n`
is bounded above by the supremum of the lower limit for `a 0` and the upper limits for `a j.succ`
(`j : Fin N`). -/
theorem liminf_inv_nat_mul_log_fin_sum_le (N : ℕ) (a : Fin (N + 1) → ℕ → ℝ≥0∞) :
    liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i : Fin (N + 1), a i n))
        atTop ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a 0 n)) atTop ⊔
        Finset.univ.sup (fun j : Fin N ↦
          limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a j.succ n)) atTop) := by
  let b : Fin N → ℕ → ℝ≥0∞ := fun j n ↦ a j.succ n
  have hlhs :
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∑ i : Fin (N + 1), a i n))
        atTop =
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a 0 n + ∑ j : Fin N, b j n))
        atTop :=
    liminf_congr (Eventually.of_forall fun n ↦
      congrArg (fun x ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log x)
        (Fin.sum_univ_succ fun i ↦ a i n))
  have hrhs :
      Finset.univ.sup (fun j : Fin N ↦
        limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (b j n)) atTop) =
      Finset.univ.sup (fun j : Fin N ↦
        limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (a j.succ n)) atTop) :=
    Finset.sup_congr rfl fun _ _ ↦ limsup_congr (Eventually.of_forall fun _ ↦ rfl)
  rw [hlhs, ← hrhs]
  exact liminf_inv_nat_mul_log_add_sum_le (a 0) Finset.univ b

end LargestTerm

end Papers.arxiv_2207_05982

end
