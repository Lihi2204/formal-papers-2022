module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v4),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Univariate Laurent Polynomials, Multi-Branched Real Inverses, and Spherical Derivatives

Core shared definitions and structural lemmas for `arXiv:2207.00707v4`:

1. **Strict univariate integer Laurent polynomials** (`IsStrictLaurentPoly`, `evalLaurentReal`)
   built on Mathlib's `LaurentPolynomial ℤ`, characterizing polynomials supported strictly on
   negative integer powers `x⁻¹, x⁻², ...` and their real evaluation on `ℝ \ {0}`.
2. **Multi-branched real inverse operator** (`branchInverse`) built on `Function.invFunOn`,
   formalizing branch-indexed real inverses on maximally monotonic intervals, the Section 2.2
   fixed-point invariance principle (`fixedPoint_branchInverse`), and the general branch-partition
   solution theorem (`mem_domain_and_eq_iff_exists_branch`).
3. **Iterated spherical differential operator** (`sphericalDerivOp`) formalizing
   `(x⁻¹ * d/dx)^n f` for Rayleigh-type formulas.

## Main declarations

* `IsStrictLaurentPoly`, `isStrictLaurentPoly_def`, `isStrictLaurentPoly_zero`,
  `isStrictLaurentPoly_T_neg_succ`, `isStrictLaurentPoly_add`, `isStrictLaurentPoly_sub`,
  `isStrictLaurentPoly_neg`, `isStrictLaurentPoly_C_mul`, `isStrictLaurentPoly_T_neg_one_mul`.
* `evalLaurentReal`, `evalLaurentReal_def`, `evalLaurentReal_zero`, `evalLaurentReal_add`,
  `evalLaurentReal_sub`, `evalLaurentReal_neg`, `evalLaurentReal_C_mul_T`,
  `evalLaurentReal_C_mul`, `evalLaurentReal_T_neg_one_mul`, `evalLaurentReal_T_neg_succ`,
  `evalLaurentReal_eq_eval₂`.
* `branchInverse`, `branchInverse_def`, `branchInverse_mem`, `apply_branchInverse`,
  `branchInverse_apply_eq`, `branchInverse_eq_iff`, `branchInverse_eq_iff_of_strictMonoOn`,
  `branchInverse_eq_iff_of_strictAntiOn`, `mem_Ico_image_of_strictMonoOn`,
  `mem_Ioc_image_of_strictAntiOn`, `fixedPoint_branchInverse`,
  `mem_domain_and_eq_iff_exists_branch`, `unique_branch_of_pairwise_disjoint`.
* `sphericalDerivOp`, `sphericalDerivOp_zero`, `sphericalDerivOp_succ`, `sphericalDerivOp_congr`.

## Source correspondence

* `GeneralizedLambertWAndDottie3.tex` (`arXiv:2207.00707v4`):
  - Definition (L303-307): `IsStrictLaurentPoly`, `evalLaurentReal`.
  - Section 2 (L404-504, L570-591): `branchInverse`, `mem_domain_and_eq_iff_exists_branch`.
  - Section 2.2 (L686-698): `fixedPoint_branchInverse`.
  - Equations (2), (6), (13), and Section 5 Rayleigh formulas: `sphericalDerivOp`.

## Formalization notes

None in this core module; see `Papers/arxiv_2207_00707/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2207_00707/Errata.lean`.
-/

public section

noncomputable section

open Filter Set
open scoped LaurentPolynomial Topology

namespace Papers.arxiv_2207_00707

/-! ### Strict univariate integer Laurent polynomials -/

/-- A univariate integer Laurent polynomial is *strict* if all coefficients at nonnegative
exponents vanish, i.e., it is `0` or a finite sum of integer multiples of negative powers `T⁻ᵐ`
(`m ≥ 1`). -/
def IsStrictLaurentPoly (p : LaurentPolynomial ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → p.coeff k = 0

/-- Definitional unfolding of `IsStrictLaurentPoly`. -/
theorem isStrictLaurentPoly_def (p : LaurentPolynomial ℤ) :
    IsStrictLaurentPoly p ↔ ∀ k : ℤ, 0 ≤ k → p.coeff k = 0 :=
  Iff.rfl

/-- Equivalent support characterization: every exponent in `p.coeff.support` is strictly
negative. -/
theorem isStrictLaurentPoly_iff_support_lt_zero (p : LaurentPolynomial ℤ) :
    IsStrictLaurentPoly p ↔ ∀ k ∈ p.coeff.support, k < 0 := by
  simp only [IsStrictLaurentPoly, Finsupp.mem_support_iff, ne_eq]
  constructor
  · intro h k hk
    by_contra hge
    push Not at hge
    exact hk (h k hge)
  · intro h k hk
    by_contra hne
    exact absurd (h k hne) (not_lt.mpr hk)

/-- The zero Laurent polynomial is strict. -/
theorem isStrictLaurentPoly_zero : IsStrictLaurentPoly 0 := fun _ _ ↦ by simp

/-- Every negative power `T^{-(m+1)}` (`m : ℕ`) is a strict Laurent polynomial. -/
theorem isStrictLaurentPoly_T_neg_succ (m : ℕ) :
    IsStrictLaurentPoly (LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ))) := by
  intro k hk
  rw [LaurentPolynomial.T_apply]
  split_ifs with heq
  · omega
  · rfl

/-- The sum of two strict Laurent polynomials is strict. -/
theorem isStrictLaurentPoly_add {p q : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) (hq : IsStrictLaurentPoly q) :
    IsStrictLaurentPoly (p + q) := fun k hk ↦ by
  simp [hp k hk, hq k hk]

/-- The difference of two strict Laurent polynomials is strict. -/
theorem isStrictLaurentPoly_sub {p q : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) (hq : IsStrictLaurentPoly q) :
    IsStrictLaurentPoly (p - q) := fun k hk ↦ by
  simp [hp k hk, hq k hk]

/-- The negation of a strict Laurent polynomial is strict. -/
theorem isStrictLaurentPoly_neg {p : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) : IsStrictLaurentPoly (-p) := fun k hk ↦ by
  simp [hp k hk]

/-- An integer scalar multiple `C a * p` of a strict Laurent polynomial is strict. -/
theorem isStrictLaurentPoly_C_mul (a : ℤ) {p : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) : IsStrictLaurentPoly (LaurentPolynomial.C a * p) := by
  intro k hk
  rw [← LaurentPolynomial.smul_eq_C_mul]
  exact mul_eq_zero_of_right a (hp k hk)

private lemma coeff_T_neg_one_mul (p : LaurentPolynomial ℤ) (k : ℤ) :
    (LaurentPolynomial.T (-1) * p).coeff k = p.coeff (k + 1) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, hp, hq]
  | C_mul_T n a =>
      rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
        ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (n + -1) a) k = (Finsupp.single n a) (k + 1)
      simp only [Finsupp.single_apply]
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · omega
      · rfl

/-- Multiplying a strict Laurent polynomial by `T (-1)` (`x⁻¹`) preserves strictness. -/
theorem isStrictLaurentPoly_T_neg_one_mul {p : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) : IsStrictLaurentPoly (LaurentPolynomial.T (-1) * p) := by
  intro k hk
  rw [coeff_T_neg_one_mul]
  exact hp (k + 1) (by omega)

/-- Real evaluation of an integer Laurent polynomial `p` at `x : ℝ` via its finitely supported
coefficients `p.coeff.sum (fun k a ↦ (a : ℝ) * x ^ k)`. -/
def evalLaurentReal (p : LaurentPolynomial ℤ) (x : ℝ) : ℝ :=
  p.coeff.sum fun k a ↦ (a : ℝ) * x ^ k

/-- Definitional unfolding of `evalLaurentReal`. -/
theorem evalLaurentReal_def (p : LaurentPolynomial ℤ) (x : ℝ) :
    evalLaurentReal p x = p.coeff.sum fun k a ↦ (a : ℝ) * x ^ k := by
  unfold evalLaurentReal
  rfl

/-- Evaluation of the zero Laurent polynomial is `0`. -/
@[simp]
theorem evalLaurentReal_zero (x : ℝ) : evalLaurentReal 0 x = 0 := by
  simp [evalLaurentReal]

/-- Real evaluation distributes over addition of integer Laurent polynomials. -/
theorem evalLaurentReal_add (p q : LaurentPolynomial ℤ) (x : ℝ) :
    evalLaurentReal (p + q) x = evalLaurentReal p x + evalLaurentReal q x := by
  unfold evalLaurentReal
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Real evaluation of a monomial `C a * T n`. -/
theorem evalLaurentReal_C_mul_T (n : ℤ) (a : ℤ) (x : ℝ) :
    evalLaurentReal (LaurentPolynomial.C a * LaurentPolynomial.T n) x = (a : ℝ) * x ^ n := by
  unfold evalLaurentReal
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.sum_single_index (by simp)

/-- Real evaluation of a monomial `T n`. -/
@[simp]
theorem evalLaurentReal_T (n : ℤ) (x : ℝ) :
    evalLaurentReal (LaurentPolynomial.T n) x = x ^ n := by
  have h1 : (LaurentPolynomial.T n : LaurentPolynomial ℤ) =
      LaurentPolynomial.C 1 * LaurentPolynomial.T n := by simp
  rw [h1, evalLaurentReal_C_mul_T, Int.cast_one, one_mul]

/-- Real evaluation of a negative power `T (-(m + 1))` equals `(x ^ (m + 1))⁻¹`. -/
theorem evalLaurentReal_T_neg_succ (m : ℕ) (x : ℝ) :
    evalLaurentReal (LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ))) x = (x ^ (m + 1))⁻¹ := by
  rw [evalLaurentReal_T, zpow_neg, zpow_natCast]

/-- Real evaluation distributes over negation of integer Laurent polynomials. -/
theorem evalLaurentReal_neg (p : LaurentPolynomial ℤ) (x : ℝ) :
    evalLaurentReal (-p) x = -evalLaurentReal p x := by
  have h := evalLaurentReal_add p (-p) x
  rw [add_neg_cancel, evalLaurentReal_zero] at h
  linarith

/-- Real evaluation distributes over subtraction of integer Laurent polynomials. -/
theorem evalLaurentReal_sub (p q : LaurentPolynomial ℤ) (x : ℝ) :
    evalLaurentReal (p - q) x = evalLaurentReal p x - evalLaurentReal q x := by
  rw [sub_eq_add_neg, evalLaurentReal_add, evalLaurentReal_neg, sub_eq_add_neg]

/-- Real evaluation of an integer scalar multiple `C a * p`. -/
theorem evalLaurentReal_C_mul (a : ℤ) (p : LaurentPolynomial ℤ) (x : ℝ) :
    evalLaurentReal (LaurentPolynomial.C a * p) x = (a : ℝ) * evalLaurentReal p x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [mul_add, evalLaurentReal_add, evalLaurentReal_add, hp, hq, mul_add]
  | C_mul_T n b =>
      rw [← mul_assoc, ← map_mul, evalLaurentReal_C_mul_T, evalLaurentReal_C_mul_T, Int.cast_mul,
        mul_assoc]

/-- Real evaluation of `T (-1) * p` at `x ≠ 0` equals `x⁻¹ * evalLaurentReal p x`. -/
theorem evalLaurentReal_T_neg_one_mul (p : LaurentPolynomial ℤ) {x : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (LaurentPolynomial.T (-1) * p) x = x⁻¹ * evalLaurentReal p x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [mul_add, evalLaurentReal_add, evalLaurentReal_add, hp, hq, mul_add]
  | C_mul_T n b =>
      rw [LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, evalLaurentReal_C_mul_T,
        evalLaurentReal_C_mul_T, zpow_add₀ hx, zpow_neg_one]
      ring

/-- On `x ≠ 0`, `evalLaurentReal p x` agrees with Mathlib's `LaurentPolynomial.eval₂`. -/
theorem evalLaurentReal_eq_eval₂ (p : LaurentPolynomial ℤ) {x : ℝ} (hx : x ≠ 0) :
    evalLaurentReal p x =
      LaurentPolynomial.eval₂ (Int.castRingHom ℝ) (Units.mk0 x hx) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [evalLaurentReal_add, map_add, hp, hq]
  | C_mul_T n a =>
      rw [evalLaurentReal_C_mul_T, map_mul, LaurentPolynomial.eval₂_C,
        LaurentPolynomial.eval₂_T, Int.coe_castRingHom, Units.val_zpow_eq_zpow_val,
        Units.val_mk0]

/-- Parity of `evalLaurentReal p (-x)` when every nonzero coefficient lies at an exponent `k`
satisfying `(-1 : ℝ) ^ k = ε`. -/
theorem evalLaurentReal_neg_arg_of_coeff_parity (p : LaurentPolynomial ℤ) (ε : ℝ)
    (hpar : ∀ k : ℤ, p.coeff k ≠ 0 → (-1 : ℝ) ^ k = ε) (x : ℝ) :
    evalLaurentReal p (-x) = ε * evalLaurentReal p x := by
  unfold evalLaurentReal
  rw [Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp only
  rw [neg_eq_neg_one_mul x, mul_zpow, hpar k (Finsupp.mem_support_iff.mp hk)]
  ring

/-! ### Multi-branched real inverse operator -/

/-- The real inverse of `f : ℝ → ℝ` restricted to a monotonic branch interval `I : Set ℝ`,
defined via `Function.invFunOn f I c₀`. -/
def branchInverse (f : ℝ → ℝ) (I : Set ℝ) (c₀ : ℝ) : ℝ :=
  Function.invFunOn f I c₀

/-- Definitional unfolding of `branchInverse`. -/
theorem branchInverse_def (f : ℝ → ℝ) (I : Set ℝ) (c₀ : ℝ) :
    branchInverse f I c₀ = Function.invFunOn f I c₀ := by
  unfold branchInverse
  rfl

/-- Whenever `c₀ ∈ f '' I`, `branchInverse f I c₀` lies in the branch interval `I`. -/
theorem branchInverse_mem {f : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} (hc : c₀ ∈ f '' I) :
    branchInverse f I c₀ ∈ I :=
  Function.invFunOn_mem hc

/-- Whenever `c₀ ∈ f '' I`, `branchInverse f I c₀` solves `f x = c₀`. -/
theorem apply_branchInverse {f : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} (hc : c₀ ∈ f '' I) :
    f (branchInverse f I c₀) = c₀ :=
  Function.invFunOn_eq hc

/-- If `f` is injective on `I` and `x ∈ I`, then `branchInverse f I (f x) = x`. -/
theorem branchInverse_apply_eq {f : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn f I)
    {x : ℝ} (hx : x ∈ I) : branchInverse f I (f x) = x :=
  hinj (branchInverse_mem ⟨x, hx, rfl⟩) hx (apply_branchInverse ⟨x, hx, rfl⟩)

/-- Characterization of `branchInverse f I c₀ = x` when `f` is injective on `I`, `c₀ ∈ f '' I`,
and `x ∈ I`. -/
theorem branchInverse_eq_iff {f : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn f I)
    {x c₀ : ℝ} (hc : c₀ ∈ f '' I) (hx : x ∈ I) : branchInverse f I c₀ = x ↔ f x = c₀ := by
  constructor
  · rintro rfl
    exact apply_branchInverse hc
  · rintro rfl
    exact branchInverse_apply_eq hinj hx

/-- Branch-inverse equivalence on a strictly increasing branch `StrictMonoOn f I`. -/
theorem branchInverse_eq_iff_of_strictMonoOn {f : ℝ → ℝ} {I : Set ℝ}
    (hmono : StrictMonoOn f I) {x c₀ : ℝ} (hc : c₀ ∈ f '' I) (hx : x ∈ I) :
    branchInverse f I c₀ = x ↔ f x = c₀ :=
  branchInverse_eq_iff hmono.injOn hc hx

/-- Branch-inverse equivalence on a strictly decreasing branch `StrictAntiOn f I`. -/
theorem branchInverse_eq_iff_of_strictAntiOn {f : ℝ → ℝ} {I : Set ℝ}
    (hanti : StrictAntiOn f I) {x c₀ : ℝ} (hc : c₀ ∈ f '' I) (hx : x ∈ I) :
    branchInverse f I c₀ = x ↔ f x = c₀ :=
  branchInverse_eq_iff hanti.injOn hc hx

/-- **Half-Open Branch Image Characterization (Increasing Case)**: if `f` is continuous on `[a, b]`
and strictly increasing on `[a, b)`, then `f '' [a, b) = [f a, f b)`. -/
theorem mem_Ico_image_of_strictMonoOn {f : ℝ → ℝ} {a b c₀ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Ico a b)) :
    c₀ ∈ f '' Ico a b ↔ c₀ ∈ Ico (f a) (f b) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hmono.monotoneOn ⟨le_rfl, hx.1.trans_lt hx.2⟩ hx hx.1, ?_⟩
    have hm : (x + b) / 2 ∈ Ico a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxm : f x < f ((x + b) / 2) := hmono hx hm (by linarith [hx.2])
    have hmb : f ((x + b) / 2) ≤ f b := by
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' (by linarith [hx.2] : (x + b) / 2 ≤ b)
        (hcont.mono (Icc_subset_Icc (by linarith [hx.1]) le_rfl))
        (⟨by linarith, by linarith⟩ : (f b + f ((x + b) / 2)) / 2 ∈ Icc (f b) (f ((x + b) / 2)))
      have hzb : z < b := lt_of_le_of_ne hz.2 fun h ↦ by rw [h] at hfz; linarith
      have hzIco : z ∈ Ico a b := ⟨by linarith [hx.1, hz.1], hzb⟩
      have hle := hmono.monotoneOn hm hzIco hz.1
      linarith
    exact lt_of_lt_of_le hxm hmb
  · rintro ⟨hfa, hfb⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb.le⟩
    have hxb : x < b := lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith
    exact ⟨x, ⟨hx.1, hxb⟩, hfx⟩

/-- **Half-Open Branch Image Characterization (Decreasing Case)**: if `f` is continuous on `[a, b]`
and strictly decreasing on `[a, b)`, then `f '' [a, b) = (f b, f a]`. -/
theorem mem_Ioc_image_of_strictAntiOn {f : ℝ → ℝ} {a b c₀ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Ico a b)) :
    c₀ ∈ f '' Ico a b ↔ c₀ ∈ Ioc (f b) (f a) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, hanti.antitoneOn ⟨le_rfl, hx.1.trans_lt hx.2⟩ hx hx.1⟩
    have hm : (x + b) / 2 ∈ Ico a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmx : f ((x + b) / 2) < f x := hanti hx hm (by linarith [hx.2])
    have hbm : f b ≤ f ((x + b) / 2) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (by linarith [hx.2] : (x + b) / 2 ≤ b)
        (hcont.mono (Icc_subset_Icc (by linarith [hx.1]) le_rfl))
        (⟨by linarith, by linarith⟩ : (f ((x + b) / 2) + f b) / 2 ∈ Icc (f ((x + b) / 2)) (f b))
      have hzb : z < b := lt_of_le_of_ne hz.2 fun h ↦ by rw [h] at hfz; linarith
      have hzIco : z ∈ Ico a b := ⟨by linarith [hx.1, hz.1], hzb⟩
      have hge := hanti.antitoneOn hm hzIco hz.1
      linarith
    exact lt_of_le_of_lt hbm hmx
  · rintro ⟨hfb, hfa⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hcont ⟨hfb.le, hfa⟩
    have hxb : x < b := lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith
    exact ⟨x, ⟨hx.1, hxb⟩, hfx⟩

/-- **Section 2.2 Fixed-Point Invariance**: any fixed point `x₀ ∈ I` of `f` (`f x₀ = x₀`) on an
injective branch `I` is also a fixed point of `branchInverse f I`. -/
theorem fixedPoint_branchInverse {f : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn f I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hfix : f x₀ = x₀) :
    branchInverse f I x₀ = x₀ :=
  (branchInverse_eq_iff hinj ⟨x₀, hx₀, hfix⟩ hx₀).mpr hfix

/-- **Branch-Partition Solution Characterization**: if `D` is covered by intervals `I : ℤ → Set ℝ`
on each of which `f` is injective, then for `x ∈ D`, `f x = c₀` holds if and only if there is a
branch `b : ℤ` with `c₀ ∈ f '' I b` and `x = branchInverse f (I b) c₀`. -/
theorem mem_domain_and_eq_iff_exists_branch {f : ℝ → ℝ} {D : Set ℝ} {I : ℤ → Set ℝ}
    (hcov : D ⊆ ⋃ b : ℤ, I b) (hinj : ∀ b : ℤ, Set.InjOn f (I b))
    {x c₀ : ℝ} (hxD : x ∈ D) :
    f x = c₀ ↔ ∃ b : ℤ, c₀ ∈ f '' I b ∧ x = branchInverse f (I b) c₀ := by
  constructor
  · intro hfx
    obtain ⟨b, hxb⟩ := mem_iUnion.mp (hcov hxD)
    refine ⟨b, ⟨x, hxb, hfx⟩, ?_⟩
    exact ((branchInverse_eq_iff (hinj b) ⟨x, hxb, hfx⟩ hxb).mpr hfx).symm
  · rintro ⟨b, hc₀, rfl⟩
    exact apply_branchInverse hc₀

/-- When the branch intervals `I b` are pairwise disjoint, any point `x` can arise from at most
one branch `b`. -/
theorem unique_branch_of_pairwise_disjoint {f : ℝ → ℝ} {I : ℤ → Set ℝ}
    (hdisj : ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (I b₁) (I b₂)) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ f '' I b₁) (hc₂ : c₀ ∈ f '' I b₂)
    (heq : branchInverse f (I b₁) c₀ = branchInverse f (I b₂) c₀) :
    b₁ = b₂ := by
  by_contra hne
  have h1 := branchInverse_mem hc₁
  have h2 := branchInverse_mem hc₂
  rw [heq] at h1
  exact Set.disjoint_left.mp (hdisj hne) h1 h2

/-! ### Iterated spherical differential operator -/

/-- The `n`-fold iterated operator `(x⁻¹ * d/dx)^n f` appearing in Rayleigh-type formulas for
spherical Bessel functions. -/
def sphericalDerivOp : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n + 1, f, x => x⁻¹ * deriv (sphericalDerivOp n f) x

/-- Base case `n = 0` of `sphericalDerivOp`. -/
@[simp]
theorem sphericalDerivOp_zero (f : ℝ → ℝ) (x : ℝ) :
    sphericalDerivOp 0 f x = f x := by
  unfold sphericalDerivOp
  rfl

/-- Inductive step `n + 1` of `sphericalDerivOp`. -/
@[simp]
theorem sphericalDerivOp_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    sphericalDerivOp (n + 1) f x = x⁻¹ * deriv (sphericalDerivOp n f) x := by
  unfold sphericalDerivOp
  rfl

/-- Local congruence of `sphericalDerivOp n f x` when `f =ᶠ[𝓝 x] g`. -/
theorem sphericalDerivOp_congr :
    ∀ (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}, f =ᶠ[𝓝 x] g →
      sphericalDerivOp n f x = sphericalDerivOp n g x
  | 0, _, _, _, hfg => hfg.eq_of_nhds
  | n + 1, f, g, x, hfg => by
      simp only [sphericalDerivOp_succ]
      congr 1
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [eventually_eventuallyEq_nhds.mpr hfg] with y hy
      exact sphericalDerivOp_congr n hy

end Papers.arxiv_2207_00707
