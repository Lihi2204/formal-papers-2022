module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Algebra.DualNumber
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.Probability.Finance.BinomialModel.OptionPricing

/-!
# Forward-Mode Automatic Differentiation on Binomial Option Pricing Lattices

This module formalizes forward-mode automatic differentiation (AD) over `DualNumber ℝ`
(`TrivSqZeroExt ℝ ℝ`) and proves differentiation soundness for multi-step binomial option pricing
lattices with respect to volatility `σ`, adapted from Section 2.3.2 and Section 3.1 of
Wunkaew, Liu, and Golubnichiy (`arXiv:2207.09033`):

1. **Dual-number primitives and elementary functions**: constants `dualConst`, seeded variable
   `dualVar`, reciprocal `dualInv` (identified with `z⁻¹`), quotient `dualDiv`, exponential
   `dualExp` (identified with `NormedSpace.exp`), square root `dualSqrt`, natural logarithm
   `dualLog`, positive-part hinge `dualMaxZero`, and European call payoff `dualCallPayoff`.
2. **Exact forward-mode AD chain rule (`IsDualDeriv`)**: compositional differentiation soundness
   (`HasDerivAt`) across arithmetic, powers, exponential, square root, logarithm, off-kink call
   payoffs, and right-hand directional derivative `HasDerivWithinAt` at the kink `f x = 0`.
3. **Binomial lattice AD and differentiation soundness**: backward lattice recursion
   `adLatticeBackwardPrice`, closed-form binomial sum expansion, exact Cox--Ross--Rubinstein (CRR)
   and linearized drift-matched binomial call pricing models (`adCrrBinomCallPrice`,
   `adPaperBinomCallPrice`, and the 10-layer model `adPaperTenLayerCallPrice`), primal equivalence
   with `ProbabilityTheory.crrCallPrice`, differentiation soundness away from strike-crossing
   volatilities, and concrete 1-layer and 10-layer AD tangent witnesses.

## Main declarations

* `Papers.«arxiv-2207.09033».dualConst`, `Papers.«arxiv-2207.09033».dualVar`,
  `Papers.«arxiv-2207.09033».dualInv`, `Papers.«arxiv-2207.09033».dualDiv`,
  `Papers.«arxiv-2207.09033».dualExp`, `Papers.«arxiv-2207.09033».dualSqrt`,
  `Papers.«arxiv-2207.09033».dualLog`, `Papers.«arxiv-2207.09033».dualMaxZero`,
  `Papers.«arxiv-2207.09033».dualCallPayoff`: forward-mode AD primitives on `DualNumber ℝ`.
* `Papers.«arxiv-2207.09033».dualInv_eq_inv`, `Papers.«arxiv-2207.09033».dualExp_eq_normedExp`:
  algebraic and analytic identifications with `TrivSqZeroExt` inversion and `NormedSpace.exp`.
* `Papers.«arxiv-2207.09033».IsDualDeriv`,
  `Papers.«arxiv-2207.09033».hasDerivWithinAt_Ici_dualMaxZero`: exact forward-mode AD soundness
  predicate, chain-rule combinators, and directional hinge derivative.
* `Papers.«arxiv-2207.09033».adLatticeBackwardPrice`,
  `Papers.«arxiv-2207.09033».adBinomUp`, `Papers.«arxiv-2207.09033».adBinomDown`,
  `Papers.«arxiv-2207.09033».adCrrUpProb`, `Papers.«arxiv-2207.09033».adPaperLinearUpProb`,
  `Papers.«arxiv-2207.09033».adCrrBinomCallPrice`,
  `Papers.«arxiv-2207.09033».adPaperBinomCallPrice`,
  `Papers.«arxiv-2207.09033».adPaperTenLayerCallPrice`: dual-number binomial pricing lattices.
* `Papers.«arxiv-2207.09033».adCrrBinomCallPrice_fst`,
  `Papers.«arxiv-2207.09033».isDualDeriv_adCrrBinomCallPrice`,
  `Papers.«arxiv-2207.09033».isDualDeriv_adPaperBinomCallPrice`: primal equivalence with
  `ProbabilityTheory.crrCallPrice` and exact volatility differentiation theorems.

## Source correspondence

* Section 2.1 & Section 2.3.2 (`arXiv:2207.09033`): forward-mode AD primitives on dual numbers,
  chain-rule propagation, and binomial lattice option pricing.
* Section 3.1 (`arXiv:2207.09033`): 10-layer binomial call pricing model and volatility tangent
  evaluation at `σ = 0.2`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped DualNumber

namespace Papers.arxiv_2207_09033

/-! ### 1. Dual-number primitives and elementary operations -/

section Primitives

/-- Embed a real constant `c : ℝ` into `DualNumber ℝ` with zero tangent part. -/
def dualConst (c : ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl c

/-- Definitional formula for `dualConst`. -/
theorem dualConst_def (c : ℝ) : dualConst c = TrivSqZeroExt.inl c :=
  rfl

/-- Primal coordinate of `dualConst c`. -/
@[simp, grind =]
theorem dualConst_fst (c : ℝ) : (dualConst c).fst = c :=
  rfl

/-- Tangent coordinate of `dualConst c`. -/
@[simp, grind =]
theorem dualConst_snd (c : ℝ) : (dualConst c).snd = 0 :=
  rfl

/-- Seed an independent real variable `x : ℝ` as `x + ε` in `DualNumber ℝ`. -/
def dualVar (x : ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl x + DualNumber.eps

/-- Definitional formula for `dualVar`. -/
theorem dualVar_def (x : ℝ) : dualVar x = TrivSqZeroExt.inl x + DualNumber.eps :=
  rfl

/-- Primal coordinate of `dualVar x`. -/
@[simp, grind =]
theorem dualVar_fst (x : ℝ) : (dualVar x).fst = x := by
  simp [dualVar]

/-- Tangent coordinate of `dualVar x`. -/
@[simp, grind =]
theorem dualVar_snd (x : ℝ) : (dualVar x).snd = 1 := by
  simp [dualVar]

/-- Dual-number reciprocal `z ↦ z.fst⁻¹ - (z.snd / z.fst ^ 2) ε`. -/
def dualInv (z : DualNumber ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl z.fst⁻¹ + TrivSqZeroExt.inr (-z.snd / z.fst ^ 2)

/-- Definitional formula for `dualInv`. -/
theorem dualInv_def (z : DualNumber ℝ) :
    dualInv z = TrivSqZeroExt.inl z.fst⁻¹ + TrivSqZeroExt.inr (-z.snd / z.fst ^ 2) :=
  rfl

/-- Primal coordinate of `dualInv z`. -/
@[simp, grind =]
theorem dualInv_fst (z : DualNumber ℝ) : (dualInv z).fst = z.fst⁻¹ := by
  simp [dualInv]

/-- Tangent coordinate of `dualInv z`. -/
@[simp, grind =]
theorem dualInv_snd (z : DualNumber ℝ) : (dualInv z).snd = -z.snd / z.fst ^ 2 := by
  simp [dualInv]

/-- `dualInv z` coincides with Mathlib's `TrivSqZeroExt` inverse `z⁻¹`. -/
theorem dualInv_eq_inv (z : DualNumber ℝ) : dualInv z = z⁻¹ := by
  ext
  · simp
  · simp only [dualInv_snd, TrivSqZeroExt.snd_inv, smul_eq_mul, op_smul_eq_mul]
    ring

/-- Dual-number quotient `z / w = z * dualInv w`. -/
def dualDiv (z w : DualNumber ℝ) : DualNumber ℝ :=
  z * dualInv w

/-- Definitional formula for `dualDiv`. -/
theorem dualDiv_def (z w : DualNumber ℝ) : dualDiv z w = z * dualInv w :=
  rfl

/-- Primal coordinate of `dualDiv z w`. -/
@[simp, grind =]
theorem dualDiv_fst (z w : DualNumber ℝ) : (dualDiv z w).fst = z.fst / w.fst := by
  simp [dualDiv, div_eq_mul_inv]

/-- Tangent coordinate of `dualDiv z w`. -/
@[simp, grind =]
theorem dualDiv_snd (z w : DualNumber ℝ) :
    (dualDiv z w).snd = (z.snd * w.fst - z.fst * w.snd) / w.fst ^ 2 := by
  simp only [dualDiv, DualNumber.snd_mul, dualInv_fst, dualInv_snd]
  by_cases hw : w.fst = 0
  · simp [hw]
  · field_simp [hw]
    ring

/-- Dual-number exponential `exp (a + b ε) = exp a + (exp a * b) ε`. -/
def dualExp (z : DualNumber ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl (Real.exp z.fst) + TrivSqZeroExt.inr (Real.exp z.fst * z.snd)

/-- Definitional formula for `dualExp`. -/
theorem dualExp_def (z : DualNumber ℝ) :
    dualExp z =
      TrivSqZeroExt.inl (Real.exp z.fst) + TrivSqZeroExt.inr (Real.exp z.fst * z.snd) :=
  rfl

/-- Primal coordinate of `dualExp z`. -/
@[simp, grind =]
theorem dualExp_fst (z : DualNumber ℝ) : (dualExp z).fst = Real.exp z.fst := by
  simp [dualExp]

/-- Tangent coordinate of `dualExp z`. -/
@[simp, grind =]
theorem dualExp_snd (z : DualNumber ℝ) : (dualExp z).snd = Real.exp z.fst * z.snd := by
  simp [dualExp]

/-- `dualExp z` coincides with Mathlib's `NormedSpace.exp z` on `DualNumber ℝ`. -/
theorem dualExp_eq_normedExp (z : DualNumber ℝ) : dualExp z = NormedSpace.exp z := by
  ext <;> simp [dualExp, Real.exp_eq_exp_ℝ]

/-- Dual-number square root `√(a + b ε) = √a + (b / (2 √a)) ε`. -/
def dualSqrt (z : DualNumber ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl √z.fst + TrivSqZeroExt.inr (z.snd / (2 * √z.fst))

/-- Definitional formula for `dualSqrt`. -/
theorem dualSqrt_def (z : DualNumber ℝ) :
    dualSqrt z = TrivSqZeroExt.inl √z.fst + TrivSqZeroExt.inr (z.snd / (2 * √z.fst)) :=
  rfl

/-- Primal coordinate of `dualSqrt z`. -/
@[simp, grind =]
theorem dualSqrt_fst (z : DualNumber ℝ) : (dualSqrt z).fst = √z.fst := by
  simp [dualSqrt]

/-- Tangent coordinate of `dualSqrt z`. -/
@[simp, grind =]
theorem dualSqrt_snd (z : DualNumber ℝ) : (dualSqrt z).snd = z.snd / (2 * √z.fst) := by
  simp [dualSqrt]

/-- Dual-number natural logarithm `log (a + b ε) = log a + (b / a) ε`. -/
def dualLog (z : DualNumber ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl (Real.log z.fst) + TrivSqZeroExt.inr (z.snd / z.fst)

/-- Definitional formula for `dualLog`. -/
theorem dualLog_def (z : DualNumber ℝ) :
    dualLog z = TrivSqZeroExt.inl (Real.log z.fst) + TrivSqZeroExt.inr (z.snd / z.fst) :=
  rfl

/-- Primal coordinate of `dualLog z`. -/
@[simp, grind =]
theorem dualLog_fst (z : DualNumber ℝ) : (dualLog z).fst = Real.log z.fst := by
  simp [dualLog]

/-- Tangent coordinate of `dualLog z`. -/
@[simp, grind =]
theorem dualLog_snd (z : DualNumber ℝ) : (dualLog z).snd = z.snd / z.fst := by
  simp [dualLog]

/-- Dual-number positive-part hinge `max (z, 0)` with right-directional tangent at `z.fst = 0`. -/
def dualMaxZero (z : DualNumber ℝ) : DualNumber ℝ :=
  if 0 < z.fst then z else if z.fst < 0 then 0 else TrivSqZeroExt.inr (max z.snd 0)

/-- Definitional formula for `dualMaxZero`. -/
theorem dualMaxZero_def (z : DualNumber ℝ) :
    dualMaxZero z =
      if 0 < z.fst then z else if z.fst < 0 then 0 else TrivSqZeroExt.inr (max z.snd 0) :=
  rfl

/-- Primal coordinate of `dualMaxZero z`. -/
@[simp, grind =]
theorem dualMaxZero_fst (z : DualNumber ℝ) : (dualMaxZero z).fst = max z.fst 0 := by
  rw [dualMaxZero_def]
  split_ifs with hpos hneg
  · exact (max_eq_left hpos.le).symm
  · exact (max_eq_right hneg.le).symm
  · have hzero : z.fst = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp [hzero]

/-- Tangent coordinate of `dualMaxZero z`. -/
@[simp, grind =]
theorem dualMaxZero_snd (z : DualNumber ℝ) :
    (dualMaxZero z).snd = if 0 < z.fst then z.snd else if z.fst < 0 then 0 else max z.snd 0 := by
  rw [dualMaxZero_def]
  split_ifs <;> simp

/-- Evaluation of `dualMaxZero` in the strictly positive region `0 < z.fst`. -/
theorem dualMaxZero_of_pos {z : DualNumber ℝ} (hz : 0 < z.fst) : dualMaxZero z = z := by
  rw [dualMaxZero_def, ite_eq_left_of_eq_true _ _ (eq_true hz)]

/-- Evaluation of `dualMaxZero` in the strictly negative region `z.fst < 0`. -/
theorem dualMaxZero_of_neg {z : DualNumber ℝ} (hz : z.fst < 0) : dualMaxZero z = 0 := by
  rw [dualMaxZero_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hz.le)),
    ite_eq_left_of_eq_true _ _ (eq_true hz)]

/-- Evaluation of `dualMaxZero` on the kink `z.fst = 0`. -/
theorem dualMaxZero_of_zero {z : DualNumber ℝ} (hz : z.fst = 0) :
    dualMaxZero z = TrivSqZeroExt.inr (max z.snd 0) := by
  rw [dualMaxZero_def, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hz])),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp [hz]))]

/-- Dual-number European call option payoff `max (z - K, 0)`. -/
def dualCallPayoff (K : ℝ) (z : DualNumber ℝ) : DualNumber ℝ :=
  dualMaxZero (z - dualConst K)

/-- Definitional formula for `dualCallPayoff`. -/
theorem dualCallPayoff_def (K : ℝ) (z : DualNumber ℝ) :
    dualCallPayoff K z = dualMaxZero (z - dualConst K) :=
  rfl

/-- Primal coordinate of `dualCallPayoff K z`. -/
@[simp, grind =]
theorem dualCallPayoff_fst (K : ℝ) (z : DualNumber ℝ) :
    (dualCallPayoff K z).fst = max (z.fst - K) 0 := by
  simp [dualCallPayoff]

/-- Primal coordinate of `dualCallPayoff K z` expressed via `ProbabilityTheory.callPayoff`. -/
theorem dualCallPayoff_fst_eq_callPayoff (K : ℝ) (z : DualNumber ℝ) :
    (dualCallPayoff K z).fst = ProbabilityTheory.callPayoff K z.fst := by
  simp [ProbabilityTheory.callPayoff_apply]

/-- Tangent coordinate of `dualCallPayoff K z`. -/
@[simp, grind =]
theorem dualCallPayoff_snd (K : ℝ) (z : DualNumber ℝ) :
    (dualCallPayoff K z).snd =
      if K < z.fst then z.snd else if z.fst < K then 0 else max z.snd 0 := by
  simp only [dualCallPayoff, dualMaxZero_snd, TrivSqZeroExt.snd_sub, dualConst_snd, sub_zero,
    TrivSqZeroExt.fst_sub, dualConst_fst, sub_pos, sub_lt_zero]

end Primitives

/-! ### 2. Exact forward-mode AD chain rule and differentiation soundness -/

section ChainRule

/-- Exact forward-mode automatic differentiation soundness predicate: at point `x : ℝ`, the
dual-number trace `F x` computes the primal value `f x` and the exact derivative `HasDerivAt`
of `f` at `x`. -/
def IsDualDeriv (F : ℝ → DualNumber ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (F x).fst = f x ∧ HasDerivAt f (F x).snd x

/-- Definitional unfolding of `IsDualDeriv`. -/
theorem isDualDeriv_def (F : ℝ → DualNumber ℝ) (f : ℝ → ℝ) (x : ℝ) :
    IsDualDeriv F f x ↔ (F x).fst = f x ∧ HasDerivAt f (F x).snd x :=
  Iff.rfl

/-- Equivalence characterization of `IsDualDeriv`. -/
@[simp, grind =]
theorem isDualDeriv_iff (F : ℝ → DualNumber ℝ) (f : ℝ → ℝ) (x : ℝ) :
    IsDualDeriv F f x ↔ (F x).fst = f x ∧ HasDerivAt f (F x).snd x :=
  Iff.rfl

/-- Extensionality in the real function argument for `IsDualDeriv`. -/
theorem IsDualDeriv.congr_func {F : ℝ → DualNumber ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hfg : ∀ y, f y = g y) :
    IsDualDeriv F g x := by
  have heq : f = g := funext hfg
  subst heq
  exact hF

/-- Forward-mode AD soundness for a constant function `dualConst c`. -/
theorem isDualDeriv_const (c x : ℝ) :
    IsDualDeriv (fun _ ↦ dualConst c) (fun _ ↦ c) x :=
  ⟨rfl, hasDerivAt_const x c⟩

/-- Forward-mode AD soundness for the independent variable `dualVar`. -/
theorem isDualDeriv_var (x : ℝ) :
    IsDualDeriv dualVar id x :=
  ⟨dualVar_fst x, (hasDerivAt_id x).congr_deriv (dualVar_snd x).symm⟩

/-- Forward-mode AD soundness for addition. -/
theorem IsDualDeriv.add {F G : ℝ → DualNumber ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hG : IsDualDeriv G g x) :
    IsDualDeriv (fun t ↦ F t + G t) (fun t ↦ f t + g t) x :=
  ⟨by simp [hF.1, hG.1], hF.2.add hG.2⟩

/-- Forward-mode AD soundness for subtraction. -/
theorem IsDualDeriv.sub {F G : ℝ → DualNumber ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hG : IsDualDeriv G g x) :
    IsDualDeriv (fun t ↦ F t - G t) (fun t ↦ f t - g t) x :=
  ⟨by simp [hF.1, hG.1], hF.2.sub hG.2⟩

/-- Forward-mode AD soundness for negation. -/
theorem IsDualDeriv.neg {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) :
    IsDualDeriv (fun t ↦ -F t) (fun t ↦ -f t) x :=
  ⟨by simp [hF.1], hF.2.neg⟩

/-- Forward-mode AD soundness for multiplication. -/
theorem IsDualDeriv.mul {F G : ℝ → DualNumber ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hG : IsDualDeriv G g x) :
    IsDualDeriv (fun t ↦ F t * G t) (fun t ↦ f t * g t) x := by
  refine ⟨by simp [hF.1, hG.1], ?_⟩
  refine (hF.2.mul hG.2).congr_deriv ?_
  simp only [DualNumber.snd_mul, hF.1, hG.1]
  ring

/-- Forward-mode AD soundness for left multiplication by a dual constant. -/
theorem IsDualDeriv.const_mul {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (c : ℝ) (hF : IsDualDeriv F f x) :
    IsDualDeriv (fun t ↦ dualConst c * F t) (fun t ↦ c * f t) x :=
  (isDualDeriv_const c x).mul hF

/-- Forward-mode AD soundness for natural-number powers. -/
theorem IsDualDeriv.pow {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (n : ℕ) :
    IsDualDeriv (fun t ↦ F t ^ n) (fun t ↦ f t ^ n) x := by
  induction n with
  | zero =>
    simpa using isDualDeriv_const 1 x
  | succ k ih =>
    simpa [pow_succ] using ih.mul hF

/-- Forward-mode AD soundness for reciprocal `dualInv` away from `g x = 0`. -/
theorem IsDualDeriv.inv {G : ℝ → DualNumber ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hG : IsDualDeriv G g x) (hgx : g x ≠ 0) :
    IsDualDeriv (fun t ↦ dualInv (G t)) (fun t ↦ (g t)⁻¹) x := by
  refine ⟨by simp [hG.1], ?_⟩
  refine (hG.2.inv hgx).congr_deriv ?_
  simp only [dualInv_snd, hG.1]

/-- Forward-mode AD soundness for quotient `dualDiv` away from `g x = 0`. -/
theorem IsDualDeriv.div {F G : ℝ → DualNumber ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hG : IsDualDeriv G g x) (hgx : g x ≠ 0) :
    IsDualDeriv (fun t ↦ dualDiv (F t) (G t)) (fun t ↦ f t / g t) x := by
  simpa [dualDiv_def, div_eq_mul_inv] using hF.mul (hG.inv hgx)

/-- Forward-mode AD soundness for exponential `dualExp`. -/
theorem IsDualDeriv.exp {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) :
    IsDualDeriv (fun t ↦ dualExp (F t)) (fun t ↦ Real.exp (f t)) x := by
  refine ⟨by simp [hF.1], ?_⟩
  exact hF.2.exp.congr_deriv (by simp [hF.1])

/-- Forward-mode AD soundness for square root `dualSqrt` on `0 < f x`. -/
theorem IsDualDeriv.sqrt {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hfx : 0 < f x) :
    IsDualDeriv (fun t ↦ dualSqrt (F t)) (fun t ↦ √(f t)) x := by
  refine ⟨by simp [hF.1], ?_⟩
  refine (hF.2.sqrt hfx.ne').congr_deriv ?_
  simp only [dualSqrt_snd, hF.1]

/-- Forward-mode AD soundness for logarithm `dualLog` on `0 < f x`. -/
theorem IsDualDeriv.log {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hfx : 0 < f x) :
    IsDualDeriv (fun t ↦ dualLog (F t)) (fun t ↦ Real.log (f t)) x := by
  refine ⟨by simp [hF.1], ?_⟩
  refine (hF.2.log hfx.ne').congr_deriv ?_
  simp only [dualLog_snd, hF.1]

/-- Forward-mode AD soundness for `dualMaxZero` in the positive region `0 < f x`. -/
theorem IsDualDeriv.maxZero_of_pos {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hfx : 0 < f x) :
    IsDualDeriv (fun t ↦ dualMaxZero (F t)) (fun t ↦ max (f t) 0) x := by
  have hFx : 0 < (F x).fst := hF.1.symm ▸ hfx
  refine ⟨by simp [hF.1, max_eq_left hfx.le], ?_⟩
  dsimp only
  rw [dualMaxZero_of_pos hFx]
  have hev : (fun t ↦ max (f t) 0) =ᶠ[nhds x] f := by
    filter_upwards [hF.2.continuousAt.eventually (lt_mem_nhds hfx)] with t ht
    exact max_eq_left ht.le
  exact hF.2.congr_of_eventuallyEq hev

/-- Forward-mode AD soundness for `dualMaxZero` in the negative region `f x < 0`. -/
theorem IsDualDeriv.maxZero_of_neg {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hfx : f x < 0) :
    IsDualDeriv (fun t ↦ dualMaxZero (F t)) (fun t ↦ max (f t) 0) x := by
  have hFx : (F x).fst < 0 := hF.1.symm ▸ hfx
  refine ⟨by simp [hF.1, max_eq_right hfx.le], ?_⟩
  dsimp only
  rw [dualMaxZero_of_neg hFx, TrivSqZeroExt.snd_zero]
  have hev : (fun t ↦ max (f t) 0) =ᶠ[nhds x] fun _ ↦ 0 := by
    filter_upwards [hF.2.continuousAt.eventually (gt_mem_nhds hfx)] with t ht
    exact max_eq_right ht.le
  exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev

/-- Forward-mode AD soundness for `dualCallPayoff K` in the in-the-money region `K < f x`. -/
theorem IsDualDeriv.callPayoff_of_gt {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (K : ℝ) (hF : IsDualDeriv F f x) (hfx : K < f x) :
    IsDualDeriv (fun t ↦ dualCallPayoff K (F t)) (fun t ↦ max (f t - K) 0) x := by
  simpa [dualCallPayoff_def] using (hF.sub (isDualDeriv_const K x)).maxZero_of_pos (sub_pos.mpr hfx)

/-- Forward-mode AD soundness for `dualCallPayoff K` in the out-of-the-money region `f x < K`. -/
theorem IsDualDeriv.callPayoff_of_lt {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (K : ℝ) (hF : IsDualDeriv F f x) (hfx : f x < K) :
    IsDualDeriv (fun t ↦ dualCallPayoff K (F t)) (fun t ↦ max (f t - K) 0) x := by
  simpa [dualCallPayoff_def] using (hF.sub (isDualDeriv_const K x)).maxZero_of_neg (sub_neg.mpr hfx)

/-- Forward-mode AD soundness for `dualCallPayoff K` when `f` is identically equal to `K`. -/
theorem IsDualDeriv.callPayoff_of_const_eq {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (K : ℝ) (hF : IsDualDeriv F f x) (hfx : ∀ t, f t = K) :
    IsDualDeriv (fun t ↦ dualCallPayoff K (F t)) (fun t ↦ max (f t - K) 0) x := by
  have hderiv0 : (F x).snd = 0 := by
    have hconst : HasDerivAt f 0 x := (hasDerivAt_const x K).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfx)
    exact hF.2.unique hconst
  have heq : (fun t ↦ max (f t - K) 0) = fun _ ↦ (0 : ℝ) := by
    ext t
    simp [hfx t]
  rw [heq]
  refine ⟨by simp [hF.1, hfx x], ?_⟩
  have hFxK : (F x).fst = K := hF.1.trans (hfx x)
  simp only [dualCallPayoff_snd, hFxK, lt_irrefl, ↓reduceIte, hderiv0, max_self]
  exact hasDerivAt_const x 0

/-- Right-hand directional derivative soundness at the hinge kink `f x = 0`:
`(dualMaxZero (F x)).snd` equals `HasDerivWithinAt` of `t ↦ max (f t) 0` on `Set.Ici x`. -/
theorem hasDerivWithinAt_Ici_dualMaxZero {F : ℝ → DualNumber ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hF : IsDualDeriv F f x) (hfx : f x = 0) :
    HasDerivWithinAt (fun t ↦ max (f t) 0) (dualMaxZero (F x)).snd (Set.Ici x) x := by
  have hFx0 : (F x).fst = 0 := hF.1.trans hfx
  rw [dualMaxZero_of_zero hFx0]
  simp only [TrivSqZeroExt.snd_inr]
  rcases lt_trichotomy (F x).snd 0 with hneg | hzero | hpos
  · rw [max_eq_right hneg.le]
    have hlim : Filter.Tendsto (fun t ↦ (t - x)⁻¹ * (f t - f x)) (nhdsWithin x (Set.Ioi x))
        (nhds (F x).snd) :=
      (Filter.Tendsto.mono_left
        (hasDerivWithinAt_iff_tendsto_slope.mp (hF.2.hasDerivWithinAt (s := Set.Ioi x)))
        (nhdsWithin_mono x fun y hy ↦ ⟨hy, ne_of_gt hy⟩)).congr
        fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hev_ioi : ∀ᶠ t in nhdsWithin x (Set.Ioi x), max (f t) 0 = 0 := by
      filter_upwards [hlim (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht_slope ht_ioi
      have htx : 0 < t - x := sub_pos.mpr ht_ioi
      have hft : f t < 0 := by
        have := mul_neg_of_pos_of_neg htx ht_slope
        rw [← mul_assoc, mul_inv_cancel₀ htx.ne', one_mul, hfx, sub_zero] at this
        exact this
      exact max_eq_right hft.le
    have hioi : HasDerivWithinAt (fun t ↦ max (f t) 0) 0 (Set.Ioi x) x :=
      (hasDerivWithinAt_const x (Set.Ioi x) 0).congr_of_eventuallyEq hev_ioi
        (by simp [hfx])
    exact hasDerivWithinAt_Ioi_iff_Ici.mp hioi
  · rw [hzero, max_self]
    have h0 : HasDerivAt f 0 x := hzero ▸ hF.2
    rw [hasDerivAt_iff_isLittleO] at h0
    rw [hasDerivWithinAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.trans_isLittleO ?_ h0).mono nhdsWithin_le_nhds
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [hfx, max_self, sub_zero, smul_zero, one_mul, Real.norm_eq_abs]
    rcases le_total (f t) 0 with hle | hge
    · rw [max_eq_right hle, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left hge]
  · rw [max_eq_left hpos.le]
    have hlim : Filter.Tendsto (fun t ↦ (t - x)⁻¹ * (f t - f x)) (nhdsWithin x (Set.Ioi x))
        (nhds (F x).snd) :=
      (Filter.Tendsto.mono_left
        (hasDerivWithinAt_iff_tendsto_slope.mp (hF.2.hasDerivWithinAt (s := Set.Ioi x)))
        (nhdsWithin_mono x fun y hy ↦ ⟨hy, ne_of_gt hy⟩)).congr
        fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hev_ioi : ∀ᶠ t in nhdsWithin x (Set.Ioi x), max (f t) 0 = f t := by
      filter_upwards [hlim (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht_slope ht_ioi
      have htx : 0 < t - x := sub_pos.mpr ht_ioi
      have hft : 0 < f t := by
        have := mul_pos htx ht_slope
        rw [← mul_assoc, mul_inv_cancel₀ htx.ne', one_mul, hfx, sub_zero] at this
        exact this
      exact max_eq_left hft.le
    have hioi : HasDerivWithinAt (fun t ↦ max (f t) 0) (F x).snd (Set.Ioi x) x :=
      (hF.2.hasDerivWithinAt.mono Set.Ioi_subset_Ici_self).congr_of_eventuallyEq hev_ioi
        (by simp [hfx])
    exact hasDerivWithinAt_Ioi_iff_Ici.mp hioi

end ChainRule

/-! ### 3. Forward-mode AD on the multi-step binomial lattice model -/

section BinomialLatticeAD

end BinomialLatticeAD
end Papers.arxiv_2207_09033
end
end

public section

noncomputable section

open Finset
open scoped DualNumber

namespace Papers.arxiv_2207_09033
section BinomialLatticeAD

private def adLatticeAux (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ) :
    ℕ → ℕ → DualNumber ℝ
  | 0, j => payoff j
  | m + 1, j =>
    dualInv R * (q * adLatticeAux R q payoff m (j + 1) +
      (1 - q) * adLatticeAux R q payoff m j)

private lemma adLatticeAux_zero (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ) (j : ℕ) :
    adLatticeAux R q payoff 0 j = payoff j :=
  rfl

private lemma adLatticeAux_succ (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ) (m j : ℕ) :
    adLatticeAux R q payoff (m + 1) j =
      dualInv R * (q * adLatticeAux R q payoff m (j + 1) +
        (1 - q) * adLatticeAux R q payoff m j) :=
  rfl

/-- Backward dynamic-programming pricing tree `V_{k, j}` on an `N`-step binomial lattice over
`DualNumber ℝ`, with gross one-step return `R`, risk-neutral up-weight `q`, and terminal
node payoffs `payoff j`. -/
def adLatticeBackwardPrice (N : ℕ) (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ)
    (k j : ℕ) : DualNumber ℝ :=
  adLatticeAux R q payoff (N - k) j

end BinomialLatticeAD
end Papers.arxiv_2207_09033
end
end

@[expose] public section

noncomputable section

open Finset
open scoped DualNumber

namespace Papers.arxiv_2207_09033
section BinomialLatticeAD

/-- Definitional piecewise backward recursion for `adLatticeBackwardPrice`. -/
theorem adLatticeBackwardPrice_def (N : ℕ) (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ)
    (k j : ℕ) :
    adLatticeBackwardPrice N R q payoff k j =
      if k < N then
        dualInv R * (q * adLatticeBackwardPrice N R q payoff (k + 1) (j + 1) +
          (1 - q) * adLatticeBackwardPrice N R q payoff (k + 1) j)
      else payoff j := by
  split_ifs with hk
  · obtain ⟨m, hm⟩ : ∃ m, N - k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hsub : N - (k + 1) = m := by omega
    change adLatticeAux R q payoff (N - k) j =
      dualInv R * (q * adLatticeAux R q payoff (N - (k + 1)) (j + 1) +
        (1 - q) * adLatticeAux R q payoff (N - (k + 1)) j)
    rw [hm, adLatticeAux, hsub]
  · have h0 : N - k = 0 := by omega
    change adLatticeAux R q payoff (N - k) j = payoff j
    rw [h0, adLatticeAux]

/-- At or beyond maturity `N ≤ k`, `adLatticeBackwardPrice` equals `payoff j`. -/
theorem adLatticeBackwardPrice_of_ge {N k : ℕ} (hk : N ≤ k) (R q : DualNumber ℝ)
    (payoff : ℕ → DualNumber ℝ) (j : ℕ) :
    adLatticeBackwardPrice N R q payoff k j = payoff j := by
  rw [adLatticeBackwardPrice_def, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hk))]

/-- At maturity `k = N`, `adLatticeBackwardPrice N R q payoff N j` equals `payoff j`. -/
@[simp, grind =]
theorem adLatticeBackwardPrice_self (N : ℕ) (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ)
    (j : ℕ) :
    adLatticeBackwardPrice N R q payoff N j = payoff j :=
  adLatticeBackwardPrice_of_ge le_rfl R q payoff j

/-- One-step backward induction relation for `adLatticeBackwardPrice` when `k < N`. -/
theorem adLatticeBackwardPrice_of_lt {N k : ℕ} (hk : k < N) (R q : DualNumber ℝ)
    (payoff : ℕ → DualNumber ℝ) (j : ℕ) :
    adLatticeBackwardPrice N R q payoff k j =
      dualInv R * (q * adLatticeBackwardPrice N R q payoff (k + 1) (j + 1) +
        (1 - q) * adLatticeBackwardPrice N R q payoff (k + 1) j) := by
  rw [adLatticeBackwardPrice_def, ite_eq_left_of_eq_true _ _ (eq_true hk)]

private lemma adLatticeAux_eq_sum (R q : DualNumber ℝ) (payoff : ℕ → DualNumber ℝ) :
    ∀ m j : ℕ, adLatticeAux R q payoff m j =
      dualInv R ^ m * ∑ i ∈ range (m + 1),
        (m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m - i) * payoff (j + i)
  | 0, j => by simp [adLatticeAux]
  | m + 1, j => by
    rw [adLatticeAux, adLatticeAux_eq_sum R q payoff m (j + 1),
      adLatticeAux_eq_sum R q payoff m j]
    set S₁ : DualNumber ℝ := ∑ i ∈ range (m + 1),
      (m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m - i) * payoff (j + 1 + i)
    set S₀ : DualNumber ℝ := ∑ i ∈ range (m + 1),
      (m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m - i) * payoff (j + i)
    have hpull : dualInv R * (q * (dualInv R ^ m * S₁) + (1 - q) * (dualInv R ^ m * S₀)) =
        dualInv R ^ (m + 1) * (q * S₁ + (1 - q) * S₀) := by
      rw [pow_succ]
      ring
    rw [hpull]
    congr 1
    have hS₁ : q * S₁ = ∑ i ∈ range (m + 1),
        (m.choose i : DualNumber ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) * payoff (j + (i + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, Nat.add_right_comm j 1 i, Nat.add_assoc j i 1]
      ring
    have hS₀ : (1 - q) * S₀ = ∑ i ∈ range (m + 1),
        (m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m + 1 - i) * payoff (j + i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hpow : (1 - q) * (1 - q) ^ (m - i) = (1 - q) ^ (m + 1 - i) := by
        rw [← pow_succ', Nat.sub_add_comm him]
      calc (1 - q) * ((m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m - i) * payoff (j + i))
          = (m.choose i : DualNumber ℝ) * q ^ i * ((1 - q) * (1 - q) ^ (m - i)) *
              payoff (j + i) := by ring
        _ = (m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m + 1 - i) * payoff (j + i) := by
            rw [hpow]
    let f : ℕ → DualNumber ℝ := fun i ↦
      ((m + 1).choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m + 1 - i) * payoff (j + i)
    have hsplit : ∑ i ∈ range (m + 2), f i =
        (∑ i ∈ range (m + 1), f (i + 1)) + f 0 :=
      sum_range_succ' f (m + 1)
    have hsplit_top : ∑ i ∈ range (m + 1), f (i + 1) =
        (∑ i ∈ range m, f (i + 1)) + f (m + 1) :=
      sum_range_succ (fun i ↦ f (i + 1)) m
    have hsplit_bot : ∑ i ∈ range (m + 1),
        ((m.choose i : DualNumber ℝ) * q ^ i * (1 - q) ^ (m + 1 - i) * payoff (j + i)) =
        f 0 + ∑ i ∈ range m,
          ((m.choose (i + 1) : DualNumber ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) *
            payoff (j + (i + 1))) := by
      rw [sum_range_succ' _ m, add_comm]
      congr 1
      · simp [f]
      · refine sum_congr rfl fun i _ ↦ ?_
        simp only [Nat.succ_sub_succ_eq_sub]
    have hsplit_up : ∑ i ∈ range (m + 1),
        ((m.choose i : DualNumber ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) * payoff (j + (i + 1))) =
        (∑ i ∈ range m,
          ((m.choose i : DualNumber ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) *
            payoff (j + (i + 1)))) + f (m + 1) := by
      rw [sum_range_succ _ m]
      congr 1
      simp [f]
    rw [hS₁, hS₀, hsplit_up, hsplit_bot, hsplit, hsplit_top]
    have hmid : (∑ i ∈ range m,
          (m.choose i : DualNumber ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) * payoff (j + (i + 1))) +
        (∑ i ∈ range m,
          (m.choose (i + 1) : DualNumber ℝ) * q ^ (i + 1) * (1 - q) ^ (m - i) *
            payoff (j + (i + 1))) =
        ∑ i ∈ range m, f (i + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [f, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
      ring
    rw [← hmid]
    abel

/-- Closed-form binomial sum expansion of the initial lattice price
`adLatticeBackwardPrice N R q payoff 0 0`. -/
theorem adLatticeBackwardPrice_zero_eq_sum (N : ℕ) (R q : DualNumber ℝ)
    (payoff : ℕ → DualNumber ℝ) :
    adLatticeBackwardPrice N R q payoff 0 0 =
      dualInv R ^ N * ∑ j ∈ range (N + 1),
        (N.choose j : DualNumber ℝ) * q ^ j * (1 - q) ^ (N - j) * payoff j := by
  simpa [adLatticeBackwardPrice] using adLatticeAux_eq_sum R q payoff N 0

/-- Primal coordinate of `adLatticeBackwardPrice N R q payoff 0 0`. -/
theorem adLatticeBackwardPrice_zero_fst (N : ℕ) (R q : DualNumber ℝ)
    (payoff : ℕ → DualNumber ℝ) :
    (adLatticeBackwardPrice N R q payoff 0 0).fst =
      (R.fst ^ N)⁻¹ * ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * q.fst ^ j * (1 - q.fst) ^ (N - j) * (payoff j).fst := by
  rw [adLatticeBackwardPrice_zero_eq_sum]
  change TrivSqZeroExt.fstHom ℝ ℝ ℝ
      (dualInv R ^ N * ∑ j ∈ range (N + 1),
        (N.choose j : DualNumber ℝ) * q ^ j * (1 - q) ^ (N - j) * payoff j) = _
  rw [map_mul, map_pow, map_sum, TrivSqZeroExt.fstHom_apply, dualInv_fst, inv_pow]
  congr 1

private lemma isDualDeriv_adLatticeAux {R_fn q_fn : ℝ → DualNumber ℝ}
    {r_real q_real : ℝ → ℝ} {payoff_fn : ℕ → ℝ → DualNumber ℝ}
    {p_real : ℕ → ℝ → ℝ} {σ : ℝ}
    (hR : IsDualDeriv R_fn r_real σ) (hR_ne : r_real σ ≠ 0)
    (hR_fst : ∀ v, (R_fn v).fst = r_real v)
    (hq : IsDualDeriv q_fn q_real σ) (hq_fst : ∀ v, (q_fn v).fst = q_real v)
    (hp_fst : ∀ j v, (payoff_fn j v).fst = p_real j v) :
    ∀ (m j : ℕ), (∀ i ≤ m, IsDualDeriv (payoff_fn (j + i)) (p_real (j + i)) σ) →
      IsDualDeriv (fun v ↦ adLatticeAux (R_fn v) (q_fn v) (fun k ↦ payoff_fn k v) m j)
        (fun v ↦ (adLatticeAux (R_fn v) (q_fn v) (fun k ↦ payoff_fn k v) m j).fst) σ
  | 0, j, hp => by
    have h0 := hp 0 le_rfl
    simpa [adLatticeAux] using h0.congr_func fun v ↦ (hp_fst j v).symm
  | m + 1, j, hp => by
    have ih1 := isDualDeriv_adLatticeAux hR hR_ne hR_fst hq hq_fst hp_fst m (j + 1)
      fun i hi ↦ by
        have h := hp (i + 1) (Nat.succ_le_succ hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
    have ih0 := isDualDeriv_adLatticeAux hR hR_ne hR_fst hq hq_fst hp_fst m j
      fun i hi ↦ hp i (Nat.le_succ_of_le hi)
    have h1q : IsDualDeriv (fun v ↦ (1 : DualNumber ℝ) - q_fn v) (fun v ↦ 1 - q_real v) σ := by
      simpa [TrivSqZeroExt.inl_one] using (isDualDeriv_const 1 σ).sub hq
    have hcomb := (hR.inv hR_ne).mul ((hq.mul ih1).add (h1q.mul ih0))
    refine hcomb.congr_func fun v ↦ ?_
    simp [adLatticeAux, hR_fst, hq_fst]

/-- Forward-mode AD differentiation soundness for `adLatticeBackwardPrice`: if `R_fn`, `q_fn`,
and all terminal payoffs `payoff_fn j` (`j ≤ N`) satisfy `IsDualDeriv` at `σ` with `r_real σ ≠ 0`
and matching primal projections, then `adLatticeBackwardPrice N (R_fn v) (q_fn v) ... 0 0`
computes the exact derivative of its primal component at `σ`. -/
theorem isDualDeriv_adLatticeBackwardPrice {N : ℕ}
    {R_fn q_fn : ℝ → DualNumber ℝ} {r_real q_real : ℝ → ℝ}
    {payoff_fn : ℕ → ℝ → DualNumber ℝ} {p_real : ℕ → ℝ → ℝ} {σ : ℝ}
    (hR : IsDualDeriv R_fn r_real σ) (hR_ne : r_real σ ≠ 0)
    (hR_fst : ∀ v, (R_fn v).fst = r_real v)
    (hq : IsDualDeriv q_fn q_real σ) (hq_fst : ∀ v, (q_fn v).fst = q_real v)
    (hp : ∀ j ≤ N, IsDualDeriv (payoff_fn j) (p_real j) σ)
    (hp_fst : ∀ j v, (payoff_fn j v).fst = p_real j v) :
    IsDualDeriv
      (fun v ↦ adLatticeBackwardPrice N (R_fn v) (q_fn v) (fun j ↦ payoff_fn j v) 0 0)
      (fun v ↦ (adLatticeBackwardPrice N (R_fn v) (q_fn v) (fun j ↦ payoff_fn j v) 0 0).fst)
      σ := by
  simpa [adLatticeBackwardPrice] using
    isDualDeriv_adLatticeAux hR hR_ne hR_fst hq hq_fst hp_fst N 0
      fun i hi ↦ by simpa using hp i hi

/-- Dual-number binomial up-factor `u(σ) = exp (σ √dt)`. -/
def adBinomUp (dt : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  dualExp (σ * dualConst √dt)

/-- Definitional formula for `adBinomUp`. -/
theorem adBinomUp_def (dt : ℝ) (σ : DualNumber ℝ) :
    adBinomUp dt σ = dualExp (σ * dualConst √dt) :=
  rfl

/-- Primal coordinate of `adBinomUp dt σ`. -/
@[simp, grind =]
theorem adBinomUp_fst (dt : ℝ) (σ : DualNumber ℝ) :
    (adBinomUp dt σ).fst = Real.exp (σ.fst * √dt) := by
  simp [adBinomUp]

/-- Tangent coordinate of `adBinomUp dt σ`. -/
@[simp, grind =]
theorem adBinomUp_snd (dt : ℝ) (σ : DualNumber ℝ) :
    (adBinomUp dt σ).snd = Real.exp (σ.fst * √dt) * (σ.snd * √dt) := by
  simp [adBinomUp]

/-- Forward-mode AD soundness for `adBinomUp dt`. -/
theorem isDualDeriv_adBinomUp (dt σ : ℝ) :
    IsDualDeriv (fun v ↦ adBinomUp dt (dualVar v)) (fun v ↦ Real.exp (v * √dt)) σ := by
  simpa [adBinomUp_def] using ((isDualDeriv_var σ).mul (isDualDeriv_const √dt σ)).exp

/-- Dual-number binomial down-factor `d(σ) = exp (-σ √dt)`. -/
def adBinomDown (dt : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  dualExp (-(σ * dualConst √dt))

/-- Definitional formula for `adBinomDown`. -/
theorem adBinomDown_def (dt : ℝ) (σ : DualNumber ℝ) :
    adBinomDown dt σ = dualExp (-(σ * dualConst √dt)) :=
  rfl

/-- Primal coordinate of `adBinomDown dt σ`. -/
@[simp, grind =]
theorem adBinomDown_fst (dt : ℝ) (σ : DualNumber ℝ) :
    (adBinomDown dt σ).fst = Real.exp (-(σ.fst * √dt)) := by
  simp [adBinomDown]

/-- Tangent coordinate of `adBinomDown dt σ`. -/
@[simp, grind =]
theorem adBinomDown_snd (dt : ℝ) (σ : DualNumber ℝ) :
    (adBinomDown dt σ).snd = Real.exp (-(σ.fst * √dt)) * -(σ.snd * √dt) := by
  simp [adBinomDown]

/-- Forward-mode AD soundness for `adBinomDown dt`. -/
theorem isDualDeriv_adBinomDown (dt σ : ℝ) :
    IsDualDeriv (fun v ↦ adBinomDown dt (dualVar v)) (fun v ↦ Real.exp (-(v * √dt))) σ := by
  simpa [adBinomDown_def] using ((isDualDeriv_var σ).mul (isDualDeriv_const √dt σ)).neg.exp

/-- Dual-number CRR risk-neutral up-probability `(exp (r dt) - d(σ)) / (u(σ) - d(σ))`. -/
def adCrrUpProb (r dt : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  dualDiv (dualConst (Real.exp (r * dt)) - adBinomDown dt σ)
    (adBinomUp dt σ - adBinomDown dt σ)

/-- Definitional formula for `adCrrUpProb`. -/
theorem adCrrUpProb_def (r dt : ℝ) (σ : DualNumber ℝ) :
    adCrrUpProb r dt σ =
      dualDiv (dualConst (Real.exp (r * dt)) - adBinomDown dt σ)
        (adBinomUp dt σ - adBinomDown dt σ) :=
  rfl

/-- Primal coordinate of `adCrrUpProb r dt σ`. -/
@[simp, grind =]
theorem adCrrUpProb_fst (r dt : ℝ) (σ : DualNumber ℝ) :
    (adCrrUpProb r dt σ).fst =
      (Real.exp (r * dt) - Real.exp (-(σ.fst * √dt))) /
        (Real.exp (σ.fst * √dt) - Real.exp (-(σ.fst * √dt))) := by
  simp [adCrrUpProb]

/-- Forward-mode AD soundness for `adCrrUpProb r dt` when `0 < dt` and `σ ≠ 0`. -/
theorem isDualDeriv_adCrrUpProb (r : ℝ) {dt σ : ℝ} (hdt : 0 < dt) (hσ : σ ≠ 0) :
    IsDualDeriv (fun v ↦ adCrrUpProb r dt (dualVar v))
      (fun v ↦ (Real.exp (r * dt) - Real.exp (-(v * √dt))) /
        (Real.exp (v * √dt) - Real.exp (-(v * √dt)))) σ := by
  have hnum := (isDualDeriv_const (Real.exp (r * dt)) σ).sub (isDualDeriv_adBinomDown dt σ)
  have hden := (isDualDeriv_adBinomUp dt σ).sub (isDualDeriv_adBinomDown dt σ)
  have hne : Real.exp (σ * √dt) - Real.exp (-(σ * √dt)) ≠ 0 := by
    rw [sub_ne_zero, ne_eq, Real.exp_eq_exp]
    intro heq
    have hprod : σ * √dt = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact hσ h0
    · exact (Real.sqrt_pos.mpr hdt).ne' h0
  simpa [adCrrUpProb_def] using hnum.div hden hne

/-- Dual-number linearized risk-neutral up-probability `1 / 2 + (r √dt) / (2 σ)`. -/
def adPaperLinearUpProb (r dt : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  dualConst (1 / 2) + dualDiv (dualConst (r * √dt)) (dualConst 2 * σ)

/-- Definitional formula for `adPaperLinearUpProb`. -/
theorem adPaperLinearUpProb_def (r dt : ℝ) (σ : DualNumber ℝ) :
    adPaperLinearUpProb r dt σ =
      dualConst (1 / 2) + dualDiv (dualConst (r * √dt)) (dualConst 2 * σ) :=
  rfl

/-- Primal coordinate of `adPaperLinearUpProb r dt σ`. -/
@[simp, grind =]
theorem adPaperLinearUpProb_fst (r dt : ℝ) (σ : DualNumber ℝ) :
    (adPaperLinearUpProb r dt σ).fst = 1 / 2 + (r * √dt) / (2 * σ.fst) := by
  simp [adPaperLinearUpProb]

/-- Tangent coordinate of `adPaperLinearUpProb r dt σ`. -/
@[simp, grind =]
theorem adPaperLinearUpProb_snd (r dt : ℝ) (σ : DualNumber ℝ) :
    (adPaperLinearUpProb r dt σ).snd = (-(r * √dt * (2 * σ.snd))) / (2 * σ.fst) ^ 2 := by
  simp [adPaperLinearUpProb]

/-- Forward-mode AD soundness for `adPaperLinearUpProb r dt` when `σ ≠ 0`. -/
theorem isDualDeriv_adPaperLinearUpProb (r dt : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsDualDeriv (fun v ↦ adPaperLinearUpProb r dt (dualVar v))
      (fun v ↦ 1 / 2 + (r * √dt) / (2 * v)) σ := by
  have hden : IsDualDeriv (fun v ↦ dualConst 2 * dualVar v) (fun v ↦ 2 * v) σ :=
    (isDualDeriv_var σ).const_mul 2
  have hdiv := (isDualDeriv_const (r * √dt) σ).div hden (mul_ne_zero two_ne_zero hσ)
  simpa [adPaperLinearUpProb_def] using (isDualDeriv_const (1 / 2) σ).add hdiv

/-- Dual-number `N`-step Cox--Ross--Rubinstein European call option price with exact risk-neutral
probabilities `adCrrUpProb`. -/
def adCrrBinomCallPrice (N : ℕ) (S₀ K r T : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  let dt := T / N
  let R := dualConst (Real.exp (r * dt))
  let u := adBinomUp dt σ
  let d := adBinomDown dt σ
  let q := adCrrUpProb r dt σ
  adLatticeBackwardPrice N R q
    (fun j ↦ dualCallPayoff K (dualConst S₀ * u ^ j * d ^ (N - j))) 0 0

/-- Definitional formula for `adCrrBinomCallPrice`. -/
theorem adCrrBinomCallPrice_def (N : ℕ) (S₀ K r T : ℝ) (σ : DualNumber ℝ) :
    adCrrBinomCallPrice N S₀ K r T σ =
      let dt := T / N
      let R := dualConst (Real.exp (r * dt))
      let u := adBinomUp dt σ
      let d := adBinomDown dt σ
      let q := adCrrUpProb r dt σ
      adLatticeBackwardPrice N R q
        (fun j ↦ dualCallPayoff K (dualConst S₀ * u ^ j * d ^ (N - j))) 0 0 :=
  rfl

/-- Dual-number `N`-step binomial European call option price using the paper's linearized
drift-matched up-probability `adPaperLinearUpProb`. -/
def adPaperBinomCallPrice (N : ℕ) (S₀ K r T : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  let dt := T / N
  let R := dualConst (Real.exp (r * dt))
  let u := adBinomUp dt σ
  let d := adBinomDown dt σ
  let q := adPaperLinearUpProb r dt σ
  adLatticeBackwardPrice N R q
    (fun j ↦ dualCallPayoff K (dualConst S₀ * u ^ j * d ^ (N - j))) 0 0

/-- Definitional formula for `adPaperBinomCallPrice`. -/
theorem adPaperBinomCallPrice_def (N : ℕ) (S₀ K r T : ℝ) (σ : DualNumber ℝ) :
    adPaperBinomCallPrice N S₀ K r T σ =
      let dt := T / N
      let R := dualConst (Real.exp (r * dt))
      let u := adBinomUp dt σ
      let d := adBinomDown dt σ
      let q := adPaperLinearUpProb r dt σ
      adLatticeBackwardPrice N R q
        (fun j ↦ dualCallPayoff K (dualConst S₀ * u ^ j * d ^ (N - j))) 0 0 :=
  rfl

/-- Dual-number 10-layer binomial European call option price (`N = 10`) used in the paper's
numerical experiments. -/
def adPaperTenLayerCallPrice (S₀ K r T : ℝ) (σ : DualNumber ℝ) : DualNumber ℝ :=
  adPaperBinomCallPrice 10 S₀ K r T σ

/-- Definitional formula for `adPaperTenLayerCallPrice`. -/
theorem adPaperTenLayerCallPrice_def (S₀ K r T : ℝ) (σ : DualNumber ℝ) :
    adPaperTenLayerCallPrice S₀ K r T σ = adPaperBinomCallPrice 10 S₀ K r T σ :=
  rfl

/-- Closed-form binomial sum for the primal coordinate of `adCrrBinomCallPrice`. -/
theorem adCrrBinomCallPrice_fst_eq_sum (N : ℕ) (S₀ K r T σ : ℝ) :
    let dt := T / N
    let R := Real.exp (r * dt)
    let u := Real.exp (σ * √dt)
    let d := Real.exp (-(σ * √dt))
    let q := ProbabilityTheory.crrRiskNeutralProb R u d
    (adCrrBinomCallPrice N S₀ K r T (dualVar σ)).fst =
      (R ^ N)⁻¹ * ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) *
          ProbabilityTheory.callPayoff K (S₀ * u ^ j * d ^ (N - j)) := by
  dsimp only
  rw [adCrrBinomCallPrice_def, adLatticeBackwardPrice_zero_fst]
  simp [ProbabilityTheory.crrRiskNeutralProb_def, ProbabilityTheory.callPayoff_apply]

/-- Primal equivalence between `adCrrBinomCallPrice` and `ProbabilityTheory.crrCallPrice`
for `1 ≤ N`, `0 < T`, `0 < σ`, under the no-arbitrage condition `|r| * √(T / N) ≤ σ`. -/
theorem adCrrBinomCallPrice_fst (N : ℕ) (S₀ K r T σ : ℝ)
    (hN : 1 ≤ N) (hT : 0 < T) (hσ : 0 < σ) (hr : |r| * √(T / N) ≤ σ) :
    (adCrrBinomCallPrice N S₀ K r T (dualVar σ)).fst =
      ProbabilityTheory.crrCallPrice N S₀ (Real.exp (r * (T / N)))
        (Real.exp (σ * √(T / N))) (Real.exp (-σ * √(T / N))) K := by
  set dt := T / N
  have hdt : 0 < dt := div_pos hT (Nat.cast_pos.mpr hN)
  have hsqrt : 0 < √dt := Real.sqrt_pos.mpr hdt
  have habs : |r * √dt| ≤ σ := by
    rwa [abs_mul, abs_of_pos hsqrt]
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  have hdt_sq : √dt * √dt = dt := Real.mul_self_sqrt hdt.le
  have hle_low : -σ * √dt ≤ r * dt := by
    calc -σ * √dt ≤ (r * √dt) * √dt := mul_le_mul_of_nonneg_right hlow hsqrt.le
      _ = r * dt := by rw [mul_assoc, hdt_sq]
  have hle_high : r * dt ≤ σ * √dt := by
    calc r * dt = (r * √dt) * √dt := by rw [mul_assoc, hdt_sq]
      _ ≤ σ * √dt := mul_le_mul_of_nonneg_right hhigh hsqrt.le
  have hdu : Real.exp (-σ * √dt) < Real.exp (σ * √dt) := by
    rw [Real.exp_lt_exp]
    have hpos : 0 < σ * √dt := mul_pos hσ hsqrt
    linarith
  have hdR : Real.exp (-σ * √dt) ≤ Real.exp (r * dt) := Real.exp_le_exp.mpr hle_low
  have hRu : Real.exp (r * dt) ≤ Real.exp (σ * √dt) := Real.exp_le_exp.mpr hle_high
  have hsub_pos : 0 < Real.exp (σ * √dt) - Real.exp (-σ * √dt) := sub_pos.mpr hdu
  have hq0 : 0 ≤ ProbabilityTheory.crrRiskNeutralProb (Real.exp (r * dt))
      (Real.exp (σ * √dt)) (Real.exp (-σ * √dt)) := by
    rw [ProbabilityTheory.crrRiskNeutralProb_def]
    exact div_nonneg (sub_nonneg.mpr hdR) hsub_pos.le
  have hq1 : ProbabilityTheory.crrRiskNeutralProb (Real.exp (r * dt))
      (Real.exp (σ * √dt)) (Real.exp (-σ * √dt)) ≤ 1 := by
    rw [ProbabilityTheory.crrRiskNeutralProb_def, div_le_one hsub_pos]
    exact sub_le_sub_right hRu _
  rw [ProbabilityTheory.crrCallPrice_def,
    ProbabilityTheory.integral_crrStock_payoff N S₀ _ _ _ ⟨hq0, hq1⟩
      (ProbabilityTheory.callPayoff K)]
  simpa [dt, neg_mul] using adCrrBinomCallPrice_fst_eq_sum N S₀ K r T σ

private lemma isDualDeriv_crrTerminalCallPayoff (N : ℕ) (S₀ K dt σ : ℝ)
    (hstrike : ∀ j ≤ N,
      S₀ * Real.exp (σ * √dt) ^ j * Real.exp (-(σ * √dt)) ^ (N - j) ≠ K) :
    ∀ j ≤ N,
      IsDualDeriv
        (fun v ↦ dualCallPayoff K
          (dualConst S₀ * adBinomUp dt (dualVar v) ^ j * adBinomDown dt (dualVar v) ^ (N - j)))
        (fun v ↦ max
          (S₀ * Real.exp (v * √dt) ^ j * Real.exp (-(v * √dt)) ^ (N - j) - K) 0) σ := by
  intro j hj
  have hstock :=
    ((isDualDeriv_const S₀ σ).mul ((isDualDeriv_adBinomUp dt σ).pow j)).mul
      ((isDualDeriv_adBinomDown dt σ).pow (N - j))
  rcases lt_or_gt_of_ne (hstrike j hj) with hlt | hgt
  · exact hstock.callPayoff_of_lt K hlt
  · exact hstock.callPayoff_of_gt K hgt

/-- Exact forward-mode AD differentiation soundness for the multi-step CRR binomial call price
`adCrrBinomCallPrice`: for `1 ≤ N`, `0 < T`, `0 < σ`, away from strike-crossing volatilities
where some terminal node equals `K`, `(adCrrBinomCallPrice N S₀ K r T (dualVar σ)).snd` equals
the exact derivative of `v ↦ (adCrrBinomCallPrice N S₀ K r T (dualVar v)).fst` at `σ`. -/
theorem isDualDeriv_adCrrBinomCallPrice (N : ℕ) (S₀ K r T σ : ℝ)
    (hN : 1 ≤ N) (hT : 0 < T) (hσ : 0 < σ)
    (hstrike : ∀ j ≤ N,
      S₀ * Real.exp (σ * √(T / N)) ^ j * Real.exp (-σ * √(T / N)) ^ (N - j) ≠ K) :
    IsDualDeriv (fun v ↦ adCrrBinomCallPrice N S₀ K r T (dualVar v))
      (fun v ↦ (adCrrBinomCallPrice N S₀ K r T (dualVar v)).fst) σ := by
  set dt := T / N
  have hdt : 0 < dt := div_pos hT (Nat.cast_pos.mpr hN)
  have hp := isDualDeriv_crrTerminalCallPayoff N S₀ K dt σ
    (by simpa [dt, neg_mul] using hstrike)
  simpa [adCrrBinomCallPrice_def, dt] using
    isDualDeriv_adLatticeBackwardPrice (isDualDeriv_const (Real.exp (r * dt)) σ)
      (Real.exp_ne_zero _) (fun _ ↦ rfl) (isDualDeriv_adCrrUpProb r hdt hσ.ne')
      (fun v ↦ by simp [adCrrUpProb]) hp (fun j v ↦ by simp)

/-- Exact forward-mode AD differentiation soundness for the paper's linearized multi-step
binomial call price `adPaperBinomCallPrice` when `σ ≠ 0` and away from strike-crossing
volatilities. -/
theorem isDualDeriv_adPaperBinomCallPrice (N : ℕ) (S₀ K r T σ : ℝ) (hσ : σ ≠ 0)
    (hstrike : ∀ j ≤ N,
      S₀ * Real.exp (σ * √(T / N)) ^ j * Real.exp (-σ * √(T / N)) ^ (N - j) ≠ K) :
    IsDualDeriv (fun v ↦ adPaperBinomCallPrice N S₀ K r T (dualVar v))
      (fun v ↦ (adPaperBinomCallPrice N S₀ K r T (dualVar v)).fst) σ := by
  set dt := T / N
  have hp := isDualDeriv_crrTerminalCallPayoff N S₀ K dt σ
    (by simpa [dt, neg_mul] using hstrike)
  simpa [adPaperBinomCallPrice_def, dt] using
    isDualDeriv_adLatticeBackwardPrice (isDualDeriv_const (Real.exp (r * dt)) σ)
      (Real.exp_ne_zero _) (fun _ ↦ rfl) (isDualDeriv_adPaperLinearUpProb r dt hσ)
      (fun v ↦ by simp [adPaperLinearUpProb]) hp (fun j v ↦ by simp)

/-- Exact forward-mode AD differentiation soundness for the 10-layer binomial call price
`adPaperTenLayerCallPrice` when `σ ≠ 0` and away from strike-crossing volatilities. -/
theorem isDualDeriv_adPaperTenLayerCallPrice (S₀ K r T σ : ℝ) (hσ : σ ≠ 0)
    (hstrike : ∀ j ≤ 10,
      S₀ * Real.exp (σ * √(T / 10)) ^ j * Real.exp (-σ * √(T / 10)) ^ (10 - j) ≠ K) :
    IsDualDeriv (fun v ↦ adPaperTenLayerCallPrice S₀ K r T (dualVar v))
      (fun v ↦ (adPaperTenLayerCallPrice S₀ K r T (dualVar v)).fst) σ :=
  isDualDeriv_adPaperBinomCallPrice 10 S₀ K r T σ hσ hstrike

end BinomialLatticeAD

/-! ### 4. Concrete non-degenerate AD evaluation witnesses -/

section Witnesses

private lemma dualCallPayoff_of_gt {K : ℝ} {z : DualNumber ℝ} (hz : K < z.fst) :
    dualCallPayoff K z = z - dualConst K :=
  dualMaxZero_of_pos (by simp [sub_pos, hz])

private lemma dualCallPayoff_of_lt {K : ℝ} {z : DualNumber ℝ} (hz : z.fst < K) :
    dualCallPayoff K z = 0 :=
  dualMaxZero_of_neg (by simp [hz])

private lemma witness_oneLayer_strike : ∀ j ≤ 1,
    (100 : ℝ) * Real.exp ((1 / 5 : ℝ) * √(1 / (1 : ℕ))) ^ j *
      Real.exp (-(1 / 5 : ℝ) * √(1 / (1 : ℕ))) ^ (1 - j) ≠ 100 := by
  intro j hj
  interval_cases j
  · simp only [Nat.cast_one, div_one, Real.sqrt_one, mul_one, pow_zero]
    have hlt : Real.exp (-(1 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · simp only [Nat.cast_one, div_one, Real.sqrt_one, mul_one, pow_one, tsub_self, pow_zero]
    have hgt : 1 < Real.exp (1 / 5 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith

/-- **1-layer linearized binomial AD witness:** at `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`, and
`σ = 1 / 5`, `adPaperBinomCallPrice` evaluates to primal value `50 * (Real.exp (1 / 5) - 1)` and
tangent `50 * Real.exp (1 / 5)`, matching `HasDerivAt` at `σ = 1 / 5`. -/
theorem witness_oneLayer_paper_ad :
    let F := fun v ↦ adPaperBinomCallPrice 1 100 100 0 1 (dualVar v)
    (F (1 / 5)).fst = 50 * (Real.exp (1 / 5) - 1) ∧
      (F (1 / 5)).snd = 50 * Real.exp (1 / 5) ∧
      HasDerivAt (fun v ↦ (F v).fst) (F (1 / 5)).snd (1 / 5) := by
  intro F
  have hderiv := (isDualDeriv_adPaperBinomCallPrice 1 100 100 0 1 (1 / 5)
    (by norm_num) witness_oneLayer_strike).2
  have hpay1 : dualCallPayoff 100
      (dualConst 100 * adBinomUp (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ 1 *
        adBinomDown (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ (1 - 1)) =
      dualConst 100 * adBinomUp 1 (dualVar (1 / 5)) - dualConst 100 := by
    rw [dualCallPayoff_of_gt (by simp)]
    simp
  have hpay0 : dualCallPayoff 100
      (dualConst 100 * adBinomUp (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ 0 *
        adBinomDown (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ (1 - 0)) = 0 :=
    dualCallPayoff_of_lt (by simp)
  have hR1 : dualInv (dualConst (Real.exp (0 * (1 / (1 : ℕ))))) = 1 := by
    ext <;> simp [dualInv]
  have hq1 : adPaperLinearUpProb 0 (1 / (1 : ℕ)) (dualVar (1 / 5)) = dualConst (1 / 2) := by
    ext <;> simp [adPaperLinearUpProb]
  have hunfold : F (1 / 5) =
      dualConst (1 / 2) * (dualConst 100 * adBinomUp 1 (dualVar (1 / 5)) - dualConst 100) := by
    dsimp only [F]
    rw [adPaperBinomCallPrice_def, adLatticeBackwardPrice_of_lt (by omega),
      adLatticeBackwardPrice_self, adLatticeBackwardPrice_self, hpay1, hpay0, hR1, hq1]
    ring
  have hfst : (F (1 / 5)).fst = 50 * (Real.exp (1 / 5) - 1) := by
    rw [hunfold]
    simp only [TrivSqZeroExt.fst_mul, dualConst_fst, TrivSqZeroExt.fst_sub, adBinomUp_fst,
      dualVar_fst, Real.sqrt_one, mul_one]
    ring
  have hsnd : (F (1 / 5)).snd = 50 * Real.exp (1 / 5) := by
    rw [hunfold]
    simp only [DualNumber.snd_mul, dualConst_fst, dualConst_snd, TrivSqZeroExt.snd_sub,
      adBinomUp_fst, dualVar_fst, Real.sqrt_one, mul_one, adBinomUp_snd, dualVar_snd, sub_zero,
      TrivSqZeroExt.fst_sub]
    ring
  exact ⟨hfst, hsnd, hderiv⟩

/-- **1-layer CRR binomial AD witness:** at `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`, and
`σ = 1 / 5`, `adCrrBinomCallPrice` evaluates to primal value
`100 * (Real.exp (1 / 5) - 1) / (Real.exp (1 / 5) + 1)` and tangent
`200 * Real.exp (1 / 5) / (Real.exp (1 / 5) + 1) ^ 2`, matching `HasDerivAt` at `σ = 1 / 5`. -/
theorem witness_oneLayer_crr_ad :
    let F := fun v ↦ adCrrBinomCallPrice 1 100 100 0 1 (dualVar v)
    (F (1 / 5)).fst = 100 * (Real.exp (1 / 5) - 1) / (Real.exp (1 / 5) + 1) ∧
      (F (1 / 5)).snd = 200 * Real.exp (1 / 5) / (Real.exp (1 / 5) + 1) ^ 2 ∧
      HasDerivAt (fun v ↦ (F v).fst) (F (1 / 5)).snd (1 / 5) := by
  intro F
  have hderiv := (isDualDeriv_adCrrBinomCallPrice 1 100 100 0 1 (1 / 5)
    (by omega) zero_lt_one (by norm_num) witness_oneLayer_strike).2
  have hpay1 : dualCallPayoff 100
      (dualConst 100 * adBinomUp (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ 1 *
        adBinomDown (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ (1 - 1)) =
      dualConst 100 * adBinomUp 1 (dualVar (1 / 5)) - dualConst 100 := by
    rw [dualCallPayoff_of_gt (by simp)]
    simp
  have hpay0 : dualCallPayoff 100
      (dualConst 100 * adBinomUp (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ 0 *
        adBinomDown (1 / (1 : ℕ)) (dualVar (1 / 5)) ^ (1 - 0)) = 0 :=
    dualCallPayoff_of_lt (by simp)
  have hR1 : dualInv (dualConst (Real.exp (0 * (1 / (1 : ℕ))))) = 1 := by
    ext <;> simp [dualInv]
  have hunfold : F (1 / 5) =
      adCrrUpProb 0 1 (dualVar (1 / 5)) *
        (dualConst 100 * adBinomUp 1 (dualVar (1 / 5)) - dualConst 100) := by
    dsimp only [F]
    rw [adCrrBinomCallPrice_def, adLatticeBackwardPrice_of_lt (by omega),
      adLatticeBackwardPrice_self, adLatticeBackwardPrice_self, hpay1, hpay0, hR1]
    simp
  set x : ℝ := Real.exp (1 / 5 : ℝ)
  have hx_eq : Real.exp (1 / 5 : ℝ) = x := rfl
  have hx1 : 1 < x := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx0 : x ≠ 0 := by linarith
  have hxadd : x + 1 ≠ 0 := by linarith
  have hxsub : x - 1 ≠ 0 := by linarith
  have hden : x - 1 / x = (x - 1) * (x + 1) / x := by
    field_simp [hx0]
    ring
  have hexp_neg : Real.exp (-(1 / 5 : ℝ)) = 1 / x := by
    rw [Real.exp_neg, hx_eq, inv_eq_one_div]
  have hq_fst : (adCrrUpProb 0 1 (dualVar (1 / 5))).fst = 1 / (x + 1) := by
    simp only [adCrrUpProb_fst, Real.exp_zero, dualVar_fst, Real.sqrt_one, mul_one]
    rw [hexp_neg, hx_eq, hden]
    field_simp [hx0, hxsub, hxadd]
  have hq_snd : (adCrrUpProb 0 1 (dualVar (1 / 5))).snd = -x / (x + 1) ^ 2 := by
    simp only [adCrrUpProb_def, dualDiv_snd, TrivSqZeroExt.fst_sub, dualConst_fst,
      adBinomDown_fst, dualVar_fst, Real.sqrt_one, mul_one, adBinomUp_fst,
      TrivSqZeroExt.snd_sub, dualConst_snd, adBinomDown_snd, dualVar_snd, adBinomUp_snd,
      Real.exp_zero]
    rw [hexp_neg, hx_eq, hden]
    field_simp [hx0, hxsub, hxadd]
    ring
  have hfst : (F (1 / 5)).fst = 100 * (x - 1) / (x + 1) := by
    rw [hunfold, TrivSqZeroExt.fst_mul, hq_fst]
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, dualConst_fst, adBinomUp_fst,
      dualVar_fst, Real.sqrt_one, mul_one]
    rw [hx_eq]
    ring
  have hsnd : (F (1 / 5)).snd = 200 * x / (x + 1) ^ 2 := by
    rw [hunfold, DualNumber.snd_mul, hq_fst, hq_snd]
    simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, dualConst_fst,
      dualConst_snd, adBinomUp_fst, dualVar_fst, Real.sqrt_one, mul_one, adBinomUp_snd,
      dualVar_snd, sub_zero, TrivSqZeroExt.fst_sub]
    rw [hx_eq]
    field_simp [hxadd]
    ring
  exact ⟨hfst, hsnd, hderiv⟩

/-- **10-layer off-kink AD witness:** at `S₀ = 105`, `K = 100`, `r = 0`, `T = 1`, and
`σ = 1 / 5`, none of the 11 terminal lattice nodes hit the strike `K = 100`, so both
`adCrrBinomCallPrice` and `adPaperTenLayerCallPrice` compute the exact volatility derivative
`HasDerivAt` at `σ = 1 / 5`. -/
theorem witness_tenLayer_offKink_ad :
    let F_crr := fun v ↦ adCrrBinomCallPrice 10 105 100 0 1 (dualVar v)
    let F_paper := fun v ↦ adPaperTenLayerCallPrice 105 100 0 1 (dualVar v)
    HasDerivAt (fun v ↦ (F_crr v).fst) (F_crr (1 / 5)).snd (1 / 5) ∧
      HasDerivAt (fun v ↦ (F_paper v).fst) (F_paper (1 / 5)).snd (1 / 5) := by
  have hstrike : ∀ j ≤ 10,
      (105 : ℝ) * Real.exp ((1 / 5 : ℝ) * √(1 / (10 : ℕ))) ^ j *
        Real.exp (-(1 / 5 : ℝ) * √(1 / (10 : ℕ))) ^ (10 - j) ≠ 100 := by
    intro j hj
    set a : ℝ := (1 / 5 : ℝ) * √(1 / (10 : ℕ))
    have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hneg_a : -(1 / 5 : ℝ) * √(1 / (10 : ℕ)) = -a := by ring
    have hpow_eq : (105 : ℝ) * Real.exp a ^ j * Real.exp (-a) ^ (10 - j) =
        105 * Real.exp (((2 * (j : ℝ)) - 10) * a) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      have hj10 : ((10 - j : ℕ) : ℝ) = 10 - (j : ℝ) := Nat.cast_sub hj
      rw [hj10]
      ring
    rw [hneg_a, hpow_eq]
    rcases le_or_gt 5 j with hj5 | hj4
    · have hnonneg : 0 ≤ ((2 * (j : ℝ)) - 10) * a := by
        have h2j : (0 : ℝ) ≤ 2 * (j : ℝ) - 10 := by
          have : (5 : ℝ) ≤ j := Nat.cast_le.mpr hj5
          linarith
        exact mul_nonneg h2j ha_pos.le
      have hexp1 : 1 ≤ Real.exp (((2 * (j : ℝ)) - 10) * a) := Real.one_le_exp hnonneg
      linarith
    · have h2j : 2 * (j : ℝ) - 10 ≤ -2 := by
        have : (j : ℝ) ≤ 4 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj4)
        linarith
      have hsqrt_gt : (1 / 4 : ℝ) < √(1 / (10 : ℕ)) := Real.lt_sqrt_of_sq_lt (by norm_num)
      have ha_gt : (1 / 20 : ℝ) < a := by
        dsimp [a]
        linarith
      have harg_lt : ((2 * (j : ℝ)) - 10) * a < -(1 / 10 : ℝ) := by
        nlinarith
      have hexp_bound : Real.exp (((2 * (j : ℝ)) - 10) * a) < 10 / 11 := by
        have h1 : Real.exp (((2 * (j : ℝ)) - 10) * a) < Real.exp (-(1 / 10 : ℝ)) :=
          Real.exp_lt_exp.mpr harg_lt
        have h2 : (11 / 10 : ℝ) < Real.exp (1 / 10 : ℝ) := by
          have := Real.add_one_lt_exp (by norm_num : (1 / 10 : ℝ) ≠ 0)
          linarith
        have h3 : Real.exp (-(1 / 10 : ℝ)) < 10 / 11 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        exact h1.trans h3
      linarith
  exact ⟨(isDualDeriv_adCrrBinomCallPrice 10 105 100 0 1 (1 / 5)
      (by omega) zero_lt_one (by norm_num) hstrike).2,
    (isDualDeriv_adPaperTenLayerCallPrice 105 100 0 1 (1 / 5) (by norm_num) hstrike).2⟩

/-- **10-layer at-the-money AD witness (`N = 10`):** at `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`,
and `σ = 1 / 5` (matching Section 3.1 of the paper), even though the central terminal node `j = 5`
satisfies `S_5(σ) = 100 = K` identically for all `σ`, `adPaperTenLayerCallPrice` still computes
the exact derivative `HasDerivAt` at `σ = 1 / 5` and matches the closed-form 10-layer call
price and volatility tangent over the in-the-money nodes `j ∈ {6, 7, 8, 9, 10}`. -/
theorem witness_tenLayer_atm_paper_ad :
    let F := fun v ↦ adPaperTenLayerCallPrice 100 100 0 1 (dualVar v)
    HasDerivAt (fun v ↦ (F v).fst) (F (1 / 5)).snd (1 / 5) ∧
      (F (1 / 5)).fst = (1 / 2 ^ 10) * ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
        (100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) - 100) ∧
      (F (1 / 5)).snd = (1 / 2 ^ 10) * ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
        (100 * ((2 * (j : ℝ) - 10) * √(1 / 10)) *
          Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10))) := by
  intro F
  set dt : ℝ := 1 / (10 : ℕ)
  have hdt : 0 < dt := by norm_num
  have hsqrt : 0 < √dt := Real.sqrt_pos.mpr hdt
  have hR := isDualDeriv_const (Real.exp (0 * dt)) (1 / 5)
  have hR_ne : Real.exp (0 * dt) ≠ 0 := Real.exp_ne_zero _
  have hq := isDualDeriv_adPaperLinearUpProb 0 dt (σ := 1 / 5) (by norm_num)
  have hu := isDualDeriv_adBinomUp dt (1 / 5)
  have hd := isDualDeriv_adBinomDown dt (1 / 5)
  have hp : ∀ j ≤ 10,
      IsDualDeriv
        (fun v ↦ dualCallPayoff 100
          (dualConst 100 * adBinomUp dt (dualVar v) ^ j * adBinomDown dt (dualVar v) ^ (10 - j)))
        (fun v ↦ max
          (100 * Real.exp (v * √dt) ^ j * Real.exp (-(v * √dt)) ^ (10 - j) - 100) 0)
        (1 / 5) := by
    intro j hj
    have hstock := ((isDualDeriv_const 100 (1 / 5)).mul (hu.pow j)).mul (hd.pow (10 - j))
    have hpow_eq : ∀ v : ℝ,
        (100 : ℝ) * Real.exp (v * √dt) ^ j * Real.exp (-(v * √dt)) ^ (10 - j) =
          100 * Real.exp ((2 * (j : ℝ) - 10) * v * √dt) := fun v ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      have hj10 : ((10 - j : ℕ) : ℝ) = 10 - (j : ℝ) := Nat.cast_sub hj
      rw [hj10]
      ring
    rcases lt_trichotomy j 5 with hj5 | rfl | hj5
    · refine hstock.callPayoff_of_lt 100 ?_
      rw [hpow_eq]
      have hneg : (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt < 0 :=
        mul_neg_of_neg_of_pos (by have : (j : ℝ) < 5 := Nat.cast_lt.mpr hj5; linarith) hsqrt
      have hexp : Real.exp ((2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt) < 1 :=
        Real.exp_lt_one_iff.mpr hneg
      linarith
    · refine hstock.callPayoff_of_const_eq 100 fun v ↦ ?_
      rw [hpow_eq]
      norm_num
    · refine hstock.callPayoff_of_gt 100 ?_
      rw [hpow_eq]
      have hpos : 0 < (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt :=
        mul_pos (by have : (5 : ℝ) < j := Nat.cast_lt.mpr hj5; linarith) hsqrt
      have hexp : 1 < Real.exp ((2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt) :=
        Real.one_lt_exp_iff.mpr hpos
      linarith
  have hderiv : HasDerivAt (fun v ↦ (F v).fst) (F (1 / 5)).snd (1 / 5) := by
    simpa [F, adPaperTenLayerCallPrice_def, adPaperBinomCallPrice_def, dt] using
      (isDualDeriv_adLatticeBackwardPrice hR hR_ne (fun _ ↦ rfl) hq
        (fun v ↦ by simp [adPaperLinearUpProb]) hp (fun j v ↦ by simp)).2
  have hsum_dual : F (1 / 5) =
      dualConst (1 / 2 ^ 10) * ∑ j ∈ range 11,
        (Nat.choose 10 j : DualNumber ℝ) *
          dualCallPayoff 100
            (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
              adBinomDown dt (dualVar (1 / 5)) ^ (10 - j)) := by
    simp only [F, adPaperTenLayerCallPrice_def, adPaperBinomCallPrice_def,
      adLatticeBackwardPrice_zero_eq_sum]
    have hR1 : dualInv (dualConst (Real.exp (0 * dt))) = 1 := by
      ext <;> simp [dualInv]
    have hq1 : adPaperLinearUpProb 0 dt (dualVar (1 / 5)) = dualConst (1 / 2) := by
      ext <;> simp [adPaperLinearUpProb]
    rw [hR1, one_pow, one_mul, hq1, mul_sum]
    have hconst_pow : ∀ (c : ℝ) (k : ℕ), dualConst c ^ k = dualConst (c ^ k) :=
      fun c k ↦ (map_pow (TrivSqZeroExt.inlHom ℝ ℝ) c k).symm
    have hconst_mul : ∀ a b : ℝ, dualConst a * dualConst b = dualConst (a * b) :=
      fun a b ↦ (map_mul (TrivSqZeroExt.inlHom ℝ ℝ) a b).symm
    have h1sub : (1 - dualConst (1 / 2)) = dualConst (1 / 2) := by
      ext <;> simp
      ring
    refine sum_congr rfl fun j hj ↦ ?_
    have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hhalf : dualConst (1 / 2) ^ j * (1 - dualConst (1 / 2)) ^ (10 - j) =
        dualConst (1 / 2 ^ 10) := by
      rw [h1sub, hconst_pow, hconst_pow, hconst_mul, ← pow_add, Nat.add_sub_of_le hj10]
      congr 1
      ring
    set payj := dualCallPayoff 100
      (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
        adBinomDown dt (dualVar (1 / 5)) ^ (10 - j))
    calc (Nat.choose 10 j : DualNumber ℝ) * dualConst (1 / 2) ^ j *
          (1 - dualConst (1 / 2)) ^ (10 - j) * payj
        = (dualConst (1 / 2) ^ j * (1 - dualConst (1 / 2)) ^ (10 - j)) *
            ((Nat.choose 10 j : DualNumber ℝ) * payj) := by ring
      _ = dualConst (1 / 2 ^ 10) * ((Nat.choose 10 j : DualNumber ℝ) * payj) := by rw [hhalf]
  have hpow_eq : ∀ (j : ℕ) (hj : j ≤ 10) (v : ℝ),
      (100 : ℝ) * Real.exp (v * √dt) ^ j * Real.exp (-(v * √dt)) ^ (10 - j) =
        100 * Real.exp ((2 * (j : ℝ) - 10) * v * √dt) := fun j hj v ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    have hj10 : ((10 - j : ℕ) : ℝ) = 10 - (j : ℝ) := Nat.cast_sub hj
    rw [hj10]
    ring
  have hfst : (F (1 / 5)).fst = (1 / 2 ^ 10) * ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
      (100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) - 100) := by
    rw [hsum_dual, TrivSqZeroExt.fst_mul, dualConst_fst]
    congr 1
    rw [show ∀ (s : Finset ℕ) (g : ℕ → DualNumber ℝ), (∑ j ∈ s, g j).fst = ∑ j ∈ s, (g j).fst
      from fun s g ↦ map_sum (TrivSqZeroExt.fstHom ℝ ℝ ℝ) g s,
      (by decide : range 11 = range 6 ∪ Icc 6 10), sum_union (by decide)]
    have hlow : ∑ j ∈ range 6,
        ((Nat.choose 10 j : DualNumber ℝ) *
          dualCallPayoff 100
            (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
              adBinomDown dt (dualVar (1 / 5)) ^ (10 - j))).fst = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hj6 : j < 6 := mem_range.mp hj
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_natCast, dualCallPayoff_fst]
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, dualConst_fst, adBinomUp_fst,
        dualVar_fst, adBinomDown_fst, hpow_eq j (by omega) (1 / 5)]
      have hnonpos : (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (by have : (j : ℝ) ≤ 5 := Nat.cast_le.mpr (show j ≤ 5 by omega); linarith) hsqrt.le
      have hle : 100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt) ≤ 100 := by
        linarith [Real.exp_le_one_iff.mpr hnonpos]
      rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
    rw [hlow, zero_add]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj6, hj10⟩ := mem_Icc.mp hj
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_natCast, dualCallPayoff_fst]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, dualConst_fst, adBinomUp_fst,
      dualVar_fst, adBinomDown_fst, hpow_eq j hj10 (1 / 5)]
    have hpos : 0 < (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt :=
      mul_pos (by have : (5 : ℝ) < j := Nat.cast_lt.mpr (show 5 < j by omega); linarith) hsqrt
    have hgt : 100 < 100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt) := by
      linarith [Real.one_lt_exp_iff.mpr hpos]
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    simp [dt]
  have hsnd : (F (1 / 5)).snd = (1 / 2 ^ 10) * ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
      (100 * ((2 * (j : ℝ) - 10) * √(1 / 10)) *
        Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10))) := by
    have hterm : ∀ j ≤ 10,
        ((Nat.choose 10 j : DualNumber ℝ) *
          dualCallPayoff 100
            (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
              adBinomDown dt (dualVar (1 / 5)) ^ (10 - j))).snd =
          if 6 ≤ j then
            (Nat.choose 10 j : ℝ) * (100 * ((2 * (j : ℝ) - 10) * √dt) *
              Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √dt))
          else 0 := by
      intro j hj
      have hstock := ((isDualDeriv_const 100 (1 / 5)).mul (hu.pow j)).mul (hd.pow (10 - j))
      have hstock_snd :
          (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
            adBinomDown dt (dualVar (1 / 5)) ^ (10 - j)).snd =
            100 * ((2 * (j : ℝ) - 10) * √dt) *
              Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √dt) := by
        have h1 : HasDerivAt (fun v ↦ 100 * Real.exp ((2 * (j : ℝ) - 10) * v * √dt))
            (100 * ((2 * (j : ℝ) - 10) * √dt) *
              Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √dt)) (1 / 5) := by
          have hlin : HasDerivAt (fun v : ℝ ↦ (2 * (j : ℝ) - 10) * v * √dt)
              ((2 * (j : ℝ) - 10) * √dt) (1 / 5) := by
            simpa using ((hasDerivAt_id (1 / 5 : ℝ)).const_mul (2 * (j : ℝ) - 10)).mul_const √dt
          simpa [mul_assoc, mul_comm, mul_left_comm] using hlin.exp.const_mul 100
        exact (hstock.2.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v ↦ (hpow_eq j hj v).symm)).unique h1
      have hstock_fst :
          (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
            adBinomDown dt (dualVar (1 / 5)) ^ (10 - j)).fst =
            100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √dt) := by
        have h1 := hstock.1; dsimp only at h1; rwa [hpow_eq j hj (1 / 5)] at h1
      rw [DualNumber.snd_mul, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, zero_mul,
        add_zero, dualCallPayoff_snd, hstock_fst, hstock_snd]
      rcases lt_trichotomy j 5 with hj5 | rfl | hj5
      · have hlt : 100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt) < 100 := by
          have hneg : (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt < 0 :=
            mul_neg_of_neg_of_pos (by have : (j : ℝ) < 5 := Nat.cast_lt.mpr hj5; linarith) hsqrt
          have := Real.exp_lt_one_iff.mpr hneg
          linarith
        have hnot6 : ¬6 ≤ j := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hlt.le)),
          ite_eq_left_of_eq_true _ _ (eq_true hlt),
          ite_eq_right_of_eq_false _ _ (eq_false hnot6), mul_zero]
      · simp [(by norm_num : (2 * (5 : ℝ) - 10) = 0)]
      · have hgt : 100 < 100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt) := by
          have hpos : 0 < (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √dt :=
            mul_pos (by have : (5 : ℝ) < j := Nat.cast_lt.mpr hj5; linarith) hsqrt
          linarith [Real.one_lt_exp_iff.mpr hpos]
        have h6 : 6 ≤ j := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hgt), ite_eq_left_of_eq_true _ _ (eq_true h6)]
    rw [hsum_dual, DualNumber.snd_mul, dualConst_fst, dualConst_snd, zero_mul, add_zero]
    congr 1
    rw [show ∀ (s : Finset ℕ) (g : ℕ → DualNumber ℝ), (∑ j ∈ s, g j).snd = ∑ j ∈ s, (g j).snd
      from fun s g ↦ map_sum (TrivSqZeroExt.sndHom ℝ ℝ) g s,
      (by decide : range 11 = range 6 ∪ Icc 6 10), sum_union (by decide)]
    have hlow : ∑ j ∈ range 6,
        ((Nat.choose 10 j : DualNumber ℝ) *
          dualCallPayoff 100
            (dualConst 100 * adBinomUp dt (dualVar (1 / 5)) ^ j *
              adBinomDown dt (dualVar (1 / 5)) ^ (10 - j))).snd = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hj6 : j < 6 := mem_range.mp hj
      rw [hterm j (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [hlow, zero_add]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj6, hj10⟩ := mem_Icc.mp hj
    rw [hterm j hj10, ite_eq_left_of_eq_true _ _ (eq_true hj6)]
    simp [dt]
  exact ⟨hderiv, hfst, hsnd⟩

end Witnesses

end Papers.arxiv_2207_09033
