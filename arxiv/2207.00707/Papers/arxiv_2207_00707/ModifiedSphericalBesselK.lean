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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Papers.arxiv_2207_00707.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modified Spherical Bessel Functions of the Second Kind and Generalized Lambert $W$

Core formalization of Section 5 of `arXiv:2207.00707v4`:

1. **Strict Laurent polynomial factors and $k_n(x)$**: recursive construction of the strict
   integer Laurent polynomials `modifiedSphericalBesselKPoly n` ($q_n(x)$) and
   `modifiedSphericalBesselK n x = q_n(x) e^{-x}`, Table 6 closed forms for `n = 0, 1, 2, 3, 4`,
   the three-term recurrence, first-order differential identities, Rayleigh's formula
   `k_n(x) = (-x)^n (x⁻¹ d/dx)^n (e^{-x}/x)`, and the positive-exponential substitution `x ↦ -s`.
2. **Positivity and branch `b = 1` monotonicity**: `k_n(x) > 0` and strict anti-monotonicity on
   `(0, ∞)` for every `n : ℕ`.
3. **Correspondence between $\mathrm{inverse}_b(k_0)$ and Lambert $W_0, W_{-1}$**: exact identities
   bridging `branchInverse (modifiedSphericalBesselK 0)` with `Real.lambertW` ($W_0$) and
   `Real.lambertWNeg` ($W_{-1}$).
4. **Proposition 4 (, Eq. 22)**: exact solution characterization for
   `q_n(x) e^{-x} = c₀` via `branchInverse`.

General-`n` pole/asymptotic/odd-order branch theorems and even-order/`k_2` worked-example
theorems continue in `ModifiedSphericalBesselKBranches` and `ModifiedSphericalBesselKExamples`.

## Main declarations

* `modifiedSphericalBesselKPoly`, `isStrictLaurentPoly_modifiedSphericalBesselKPoly`,
  `modifiedSphericalBesselK`, `modifiedSphericalBesselK_zero_eq`,
  `modifiedSphericalBesselK_one_eq`, `modifiedSphericalBesselK_two_eq`,
  `modifiedSphericalBesselK_three_eq`, `modifiedSphericalBesselK_four_eq`,
  `exists_strictLaurentPoly_neg_subst`.
* `modifiedSphericalBesselK_add_two`, `hasDerivAt_modifiedSphericalBesselK`,
  `deriv_modifiedSphericalBesselK`, `deriv_modifiedSphericalBesselK_succ`,
  `modifiedSphericalBesselK_eq_rayleigh`.
* `evalLaurentReal_modifiedSphericalBesselKPoly_pos`, `modifiedSphericalBesselK_pos_of_pos`,
  `deriv_modifiedSphericalBesselK_neg_of_pos`, `modifiedSphericalBesselK_strictAntiOn_Ioi`.
* `branchInverse_k0_Ioi_eq_lambertW`, `k0_strictAntiOn_Ico`, `k0_strictMonoOn_Iio`,
  `branchInverse_k0_Ico_eq_lambertW`, `branchInverse_k0_Iio_eq_lambertWNeg`,
  `lambertW_eq_branchInverse_k0_of_pos`, `lambertW_eq_branchInverse_k0_of_neg`,
  `lambertWNeg_eq_branchInverse_k0`.
* `prop4_modifiedSphericalBesselK_eq_iff`, `prop4_branch_solutions`.

## Source correspondence

* `GeneralizedLambertWAndDottie3.tex` (`arXiv:2207.00707v4`):
  - Table 6, Rayleigh formula & `x ↦ -s` substitution (L1166–1209): `modifiedSphericalBesselKPoly`,
    `modifiedSphericalBesselK`, `modifiedSphericalBesselK_eq_rayleigh`,
    `exists_strictLaurentPoly_neg_subst`.
  - Positive branch monotonicity (L1231–1243): `modifiedSphericalBesselK_strictAntiOn_Ioi`.
  - Lambert $W$ correspondence (L1267–1288): `branchInverse_k0_*`,
    `lambertW_eq_branchInverse_k0_*`, `lambertWNeg_eq_branchInverse_k0`.
  - Proposition 4 (L1304–1325): `prop4_modifiedSphericalBesselK_eq_iff`, `prop4_branch_solutions`.

## Formalization Notes

* Equation (17) (, L1172) swaps `q_{n-1}` and `q_{n-2}`, and Equations
  (19)–(21) and displays at L1279–1288 write `1 / W_b(x)` on `-1/e ≤ x < 0` instead of
  `W_b(1/x)` on `x ≤ -e`. See `Papers/arxiv_2207_00707/Errata.lean` and `README.md`.
-/

public section

noncomputable section

open Filter Set Real
open scoped LaurentPolynomial Topology

namespace Papers.arxiv_2207_00707

/-! ### Strict Laurent polynomial factors `q_n(x)` and `k_n(x) = q_n(x) e^{-x}` -/

/-- The strict integer Laurent polynomial `q_n(x)` multiplying `e^{-x}` in the modified spherical
Bessel function of the second kind `k_n(x)`, defined recursively from `q_0(x) = T⁻¹` and
`q_1(x) = T⁻² + T⁻¹` via `q_{n+2}(x) = q_n(x) + (2n + 3) T⁻¹ q_{n+1}(x)`. -/
def modifiedSphericalBesselKPoly : ℕ → LaurentPolynomial ℤ
  | 0 => LaurentPolynomial.T (-1)
  | 1 => LaurentPolynomial.T (-2) + LaurentPolynomial.T (-1)
  | n + 2 =>
      modifiedSphericalBesselKPoly n +
        LaurentPolynomial.C (2 * (n : ℤ) + 3) *
          (LaurentPolynomial.T (-1) * modifiedSphericalBesselKPoly (n + 1))

/-- Base value `q_0 = T (-1)`. -/
@[simp]
theorem modifiedSphericalBesselKPoly_zero :
    modifiedSphericalBesselKPoly 0 = LaurentPolynomial.T (-1) := by
  unfold modifiedSphericalBesselKPoly
  rfl

/-- Base value `q_1 = T (-2) + T (-1)`. -/
@[simp]
theorem modifiedSphericalBesselKPoly_one :
    modifiedSphericalBesselKPoly 1 = LaurentPolynomial.T (-2) + LaurentPolynomial.T (-1) := by
  unfold modifiedSphericalBesselKPoly
  rfl

/-- Recurrence relation `q_{n+2} = q_n + C (2n + 3) * (T (-1) * q_{n+1})`. -/
@[simp]
theorem modifiedSphericalBesselKPoly_add_two (n : ℕ) :
    modifiedSphericalBesselKPoly (n + 2) =
      modifiedSphericalBesselKPoly n +
        LaurentPolynomial.C (2 * (n : ℤ) + 3) *
          (LaurentPolynomial.T (-1) * modifiedSphericalBesselKPoly (n + 1)) := by
  rcases n with _ | _ | _ <;> rfl

/-- Every `modifiedSphericalBesselKPoly n` is a strict univariate integer Laurent polynomial. -/
theorem isStrictLaurentPoly_modifiedSphericalBesselKPoly :
    ∀ n : ℕ, IsStrictLaurentPoly (modifiedSphericalBesselKPoly n)
  | 0 => isStrictLaurentPoly_T_neg_succ 0
  | 1 => isStrictLaurentPoly_add (isStrictLaurentPoly_T_neg_succ 1)
      (isStrictLaurentPoly_T_neg_succ 0)
  | n + 2 => isStrictLaurentPoly_add (isStrictLaurentPoly_modifiedSphericalBesselKPoly n)
      (isStrictLaurentPoly_C_mul _ (isStrictLaurentPoly_T_neg_one_mul
        (isStrictLaurentPoly_modifiedSphericalBesselKPoly (n + 1))))

/-- The modified spherical Bessel function of the second kind `k_n(x) = q_n(x) e^{-x}` in the
exponential-Laurent normalization of `arXiv:2207.00707v4`. -/
def modifiedSphericalBesselK (n : ℕ) (x : ℝ) : ℝ :=
  evalLaurentReal (modifiedSphericalBesselKPoly n) x * Real.exp (-x)

/-- Definitional unfolding of `modifiedSphericalBesselK`. -/
theorem modifiedSphericalBesselK_def (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselK n x =
      evalLaurentReal (modifiedSphericalBesselKPoly n) x * Real.exp (-x) := by
  unfold modifiedSphericalBesselK
  rfl

/-- Table 6 (`n = 0`): `k_0(x) = (1 / x) e^{-x}`. -/
theorem modifiedSphericalBesselK_zero_eq (x : ℝ) :
    modifiedSphericalBesselK 0 x = (1 / x) * Real.exp (-x) := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselKPoly_zero, evalLaurentReal_T,
    zpow_neg_one, one_div]

/-- Table 6 (`n = 1`): `k_1(x) = (1 / x^2 + 1 / x) e^{-x}`. -/
theorem modifiedSphericalBesselK_one_eq (x : ℝ) :
    modifiedSphericalBesselK 1 x = (1 / x ^ 2 + 1 / x) * Real.exp (-x) := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselKPoly_one, evalLaurentReal_add,
    evalLaurentReal_T, evalLaurentReal_T, show (-2 : ℤ) = -((1 + 1 : ℕ) : ℤ) by norm_num,
    zpow_neg, zpow_natCast, zpow_neg_one, one_div, one_div]

/-- Three-term recurrence `k_{n+2}(x) = k_n(x) + ((2n + 3) / x) k_{n+1}(x)` for `x ≠ 0`. -/
theorem modifiedSphericalBesselK_add_two (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK (n + 2) x =
      modifiedSphericalBesselK n x +
        (2 * (n : ℝ) + 3) / x * modifiedSphericalBesselK (n + 1) x := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselKPoly_add_two, evalLaurentReal_add,
    evalLaurentReal_C_mul, evalLaurentReal_T_neg_one_mul _ hx, modifiedSphericalBesselK_def,
    modifiedSphericalBesselK_def]
  push_cast
  ring

/-- Table 6 (`n = 2`): `k_2(x) = (3 / x^3 + 3 / x^2 + 1 / x) e^{-x}` for `x ≠ 0`. -/
theorem modifiedSphericalBesselK_two_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK 2 x = (3 / x ^ 3 + 3 / x ^ 2 + 1 / x) * Real.exp (-x) := by
  rw [modifiedSphericalBesselK_add_two 0 hx, modifiedSphericalBesselK_zero_eq,
    modifiedSphericalBesselK_one_eq]
  push_cast
  field_simp [hx]
  ring

/-- Table 6 (`n = 3`): `k_3(x) = (15 / x^4 + 15 / x^3 + 6 / x^2 + 1 / x) e^{-x}` for `x ≠ 0`. -/
theorem modifiedSphericalBesselK_three_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK 3 x =
      (15 / x ^ 4 + 15 / x ^ 3 + 6 / x ^ 2 + 1 / x) * Real.exp (-x) := by
  rw [modifiedSphericalBesselK_add_two 1 hx, modifiedSphericalBesselK_one_eq,
    modifiedSphericalBesselK_two_eq hx]
  push_cast
  field_simp [hx]
  ring

/-- Table 6 (`n = 4`):
`k_4(x) = (105 / x^5 + 105 / x^4 + 45 / x^3 + 10 / x^2 + 1 / x) e^{-x}` for `x ≠ 0`. -/
theorem modifiedSphericalBesselK_four_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK 4 x =
      (105 / x ^ 5 + 105 / x ^ 4 + 45 / x ^ 3 + 10 / x ^ 2 + 1 / x) * Real.exp (-x) := by
  rw [modifiedSphericalBesselK_add_two 2 hx, modifiedSphericalBesselK_two_eq hx,
    modifiedSphericalBesselK_three_eq hx]
  push_cast
  field_simp [hx]
  ring

/-- **Positive-exponential substitution (`x ↦ -s`, Section 5, L1206–1209)**: substituting
`x ↦ -s` transforms a strict integer Laurent polynomial multiplying `e^x` into a strict integer
Laurent polynomial multiplying `e^{-s}`. -/
theorem exists_strictLaurentPoly_neg_subst {p : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) :
    ∃ q : LaurentPolynomial ℤ, IsStrictLaurentPoly q ∧
      (∀ s : ℝ, evalLaurentReal p (-s) = evalLaurentReal q s) ∧
      (∀ x s : ℝ, x = -s →
        evalLaurentReal p x * Real.exp x = evalLaurentReal q s * Real.exp (-s)) := by
  let term (k : ℤ) : LaurentPolynomial ℤ :=
    LaurentPolynomial.C ((-1 : ℤ) ^ (-k).toNat * p.coeff k) * LaurentPolynomial.T k
  let q : LaurentPolynomial ℤ := ∑ k ∈ p.coeff.support, term k
  have hsupp : ∀ k ∈ p.coeff.support, k < 0 := (isStrictLaurentPoly_iff_support_lt_zero p).mp hp
  have hq_strict : IsStrictLaurentPoly q := by
    refine Finset.sum_induction term IsStrictLaurentPoly
      (fun _ _ ha hb ↦ isStrictLaurentPoly_add ha hb) isStrictLaurentPoly_zero fun k hk ↦ ?_
    have hk_neg : k < 0 := hsupp k hk
    have hkeq : k = -(((-k).toNat - 1 + 1 : ℕ) : ℤ) := by omega
    dsimp only [term]
    rw [hkeq]
    exact isStrictLaurentPoly_C_mul _ (isStrictLaurentPoly_T_neg_succ _)
  have hsum : ∀ S : Finset ℤ, (∀ k ∈ S, k < 0) → ∀ s : ℝ,
      evalLaurentReal (∑ k ∈ S, term k) s = ∑ k ∈ S, (p.coeff k : ℝ) * (-s) ^ k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _ s
        simp
    | insert k S hkS ih =>
        intro hS s
        rw [Finset.sum_insert hkS, evalLaurentReal_add, Finset.sum_insert hkS,
          ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)]
        congr 1
        dsimp only [term]
        rw [evalLaurentReal_C_mul_T]
        have hk_neg : k < 0 := hS k (Finset.mem_insert_self k S)
        set m : ℕ := (-k).toNat
        have hkeq : k = -(m : ℤ) := by omega
        have hneg1 : (-1 : ℝ) ^ (-(m : ℤ)) = (-1 : ℝ) ^ m := by
          rw [zpow_neg, zpow_natCast]
          exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)
        rw [hkeq, neg_eq_neg_one_mul s, mul_zpow, hneg1, zpow_neg, zpow_natCast]
        push_cast
        ring
  have hq_eval : ∀ s : ℝ, evalLaurentReal p (-s) = evalLaurentReal q s := by
    intro s
    rw [hsum p.coeff.support hsupp s, evalLaurentReal_def]
    rfl
  refine ⟨q, hq_strict, hq_eval, fun x s hxs ↦ ?_⟩
  subst hxs
  rw [hq_eval s]

/-! ### Derivatives and Rayleigh's formula for `k_n(x)` -/

private lemma hasDerivAt_modifiedSphericalBesselK_pair :
    ∀ n : ℕ, ∀ {x : ℝ}, x ≠ 0 →
      HasDerivAt (modifiedSphericalBesselK n)
        ((n : ℝ) / x * modifiedSphericalBesselK n x - modifiedSphericalBesselK (n + 1) x) x ∧
      HasDerivAt (modifiedSphericalBesselK (n + 1))
        (((n + 1 : ℕ) : ℝ) / x * modifiedSphericalBesselK (n + 1) x -
          modifiedSphericalBesselK (n + 2) x) x
  | 0, x, hx => by
      have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x :=
        ((hasDerivAt_inv hx).congr_of_eventuallyEq (Eventually.of_forall one_div)).congr_deriv
          (by ring)
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h0 : HasDerivAt (fun t : ℝ ↦ (1 / t) * Real.exp (-t))
          (-(1 / x ^ 2 + 1 / x) * Real.exp (-x)) x := by
        convert hd_inv.mul hd_exp using 1
        field_simp [hx]
        ring
      have h0' : HasDerivAt (modifiedSphericalBesselK 0)
          (((0 : ℕ) : ℝ) / x * modifiedSphericalBesselK 0 x - modifiedSphericalBesselK 1 x) x := by
        refine (h0.congr_of_eventuallyEq
          (Eventually.of_forall modifiedSphericalBesselK_zero_eq)).congr_deriv ?_
        rw [modifiedSphericalBesselK_one_eq]
        push_cast
        ring
      have hd_inv2 : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) (-2 / x ^ 3) x :=
        (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ one_div (t ^ 2))).congr_deriv
          (by field_simp [hx]; ring)
      have hd_sum : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2 + 1 / t) (-2 / x ^ 3 + -1 / x ^ 2) x :=
        hd_inv2.add hd_inv
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / t ^ 2 + 1 / t) * Real.exp (-t))
          ((1 / x) * ((1 / x ^ 2 + 1 / x) * Real.exp (-x)) -
            (3 / x ^ 3 + 3 / x ^ 2 + 1 / x) * Real.exp (-x)) x := by
        convert hd_sum.mul hd_exp using 1
        field_simp [hx]
        ring
      have h1' : HasDerivAt (modifiedSphericalBesselK 1)
          (((0 + 1 : ℕ) : ℝ) / x * modifiedSphericalBesselK 1 x -
            modifiedSphericalBesselK 2 x) x := by
        refine (h1.congr_of_eventuallyEq
          (Eventually.of_forall modifiedSphericalBesselK_one_eq)).congr_deriv ?_
        rw [modifiedSphericalBesselK_one_eq, modifiedSphericalBesselK_two_eq hx]
        push_cast
        ring
      exact ⟨h0', h1'⟩
  | n + 1, x, hx => by
      obtain ⟨ih0, ih1⟩ := hasDerivAt_modifiedSphericalBesselK_pair n hx
      refine ⟨ih1, ?_⟩
      have hcoef : HasDerivAt (fun t : ℝ ↦ (2 * (n : ℝ) + 3) / t)
          (-(2 * (n : ℝ) + 3) / x ^ 2) x :=
        (((hasDerivAt_inv hx).const_mul (2 * (n : ℝ) + 3)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (div_eq_mul_inv (2 * (n : ℝ) + 3) t).symm)).congr_deriv
          (by ring)
      have hsum : HasDerivAt (fun t : ℝ ↦ modifiedSphericalBesselK n t +
          (2 * (n : ℝ) + 3) / t * modifiedSphericalBesselK (n + 1) t)
          (((n : ℝ) / x * modifiedSphericalBesselK n x - modifiedSphericalBesselK (n + 1) x) +
            (-(2 * (n : ℝ) + 3) / x ^ 2 * modifiedSphericalBesselK (n + 1) x +
              (2 * (n : ℝ) + 3) / x * (((n + 1 : ℕ) : ℝ) / x *
                modifiedSphericalBesselK (n + 1) x - modifiedSphericalBesselK (n + 2) x))) x :=
        ih0.add (hcoef.mul ih1)
      have hev : (fun t : ℝ ↦ modifiedSphericalBesselK n t +
          (2 * (n : ℝ) + 3) / t * modifiedSphericalBesselK (n + 1) t) =ᶠ[𝓝 x]
          modifiedSphericalBesselK (n + 2) := by
        filter_upwards [eventually_ne_nhds hx] with t ht
        exact (modifiedSphericalBesselK_add_two n ht).symm
      refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [modifiedSphericalBesselK_add_two (n + 1) hx, modifiedSphericalBesselK_add_two n hx]
      push_cast
      field_simp [hx]
      ring

/-- Derivative formula `k_n'(x) = (n / x) k_n(x) - k_{n+1}(x)` for `x ≠ 0`. -/
theorem hasDerivAt_modifiedSphericalBesselK (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (modifiedSphericalBesselK n)
      ((n : ℝ) / x * modifiedSphericalBesselK n x - modifiedSphericalBesselK (n + 1) x) x :=
  (hasDerivAt_modifiedSphericalBesselK_pair n hx).1

/-- `deriv (modifiedSphericalBesselK n) x` for `x ≠ 0`. -/
theorem deriv_modifiedSphericalBesselK (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (modifiedSphericalBesselK n) x =
      (n : ℝ) / x * modifiedSphericalBesselK n x - modifiedSphericalBesselK (n + 1) x :=
  (hasDerivAt_modifiedSphericalBesselK n hx).deriv

/-- Alternative lowering-free derivative identity `k_{n+1}'(x) = -((n + 2) / x) k_{n+1}(x) - k_n(x)`
for `x ≠ 0`. -/
theorem deriv_modifiedSphericalBesselK_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (modifiedSphericalBesselK (n + 1)) x =
      -(((n : ℝ) + 2) / x * modifiedSphericalBesselK (n + 1) x + modifiedSphericalBesselK n x) := by
  rw [deriv_modifiedSphericalBesselK (n + 1) hx, modifiedSphericalBesselK_add_two n hx]
  push_cast
  field_simp [hx]
  ring

private lemma sphericalDerivOp_exp_div (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sphericalDerivOp n (fun t ↦ Real.exp (-t) / t) x =
      (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * modifiedSphericalBesselK n x := by
  induction n generalizing x with
  | zero =>
      rw [sphericalDerivOp_zero, modifiedSphericalBesselK_zero_eq, one_div, pow_zero,
        Nat.cast_zero, neg_zero, zpow_zero, one_mul, one_mul, div_eq_mul_inv, mul_comm]
  | succ n ih =>
      rw [sphericalDerivOp_succ]
      have hd : HasDerivAt (sphericalDerivOp n (fun t ↦ Real.exp (-t) / t))
          ((-1 : ℝ) ^ n * (-(n : ℝ) * x ^ (-(n : ℤ) - 1) * modifiedSphericalBesselK n x +
            x ^ (-(n : ℤ)) * ((n : ℝ) / x * modifiedSphericalBesselK n x -
              modifiedSphericalBesselK (n + 1) x))) x := by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℤ))) (-(n : ℝ) * x ^ (-(n : ℤ) - 1)) x := by
          simpa using hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)
        have hprod := (hpow.mul (hasDerivAt_modifiedSphericalBesselK n hx)).const_mul ((-1 : ℝ) ^ n)
        refine hprod.congr_of_eventuallyEq ?_
        filter_upwards [eventually_ne_nhds hx] with t ht
        simpa only [Pi.mul_apply, mul_assoc] using ih ht
      rw [hd.deriv]
      have hz1 : x⁻¹ * x ^ (-(n : ℤ) - 1) = x ^ (-((n + 1 : ℕ) : ℤ)) * x⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add₀ hx, ← zpow_add₀ hx]
        congr 1
        omega
      have hz2 : x⁻¹ * (x ^ (-(n : ℤ)) * ((n : ℝ) / x)) =
          (n : ℝ) * (x ^ (-((n + 1 : ℕ) : ℤ)) * x⁻¹) := by
        rw [div_eq_mul_inv, ← zpow_neg_one]
        calc x ^ (-1 : ℤ) * (x ^ (-(n : ℤ)) * ((n : ℝ) * x ^ (-1 : ℤ)))
            = (n : ℝ) * (x ^ (-1 : ℤ) * x ^ (-(n : ℤ)) * x ^ (-1 : ℤ)) := by ring
          _ = (n : ℝ) * x ^ (-((n + 1 : ℕ) : ℤ) + -1) := by
              rw [← zpow_add₀ hx, ← zpow_add₀ hx]
              congr 2
              omega
          _ = (n : ℝ) * (x ^ (-((n + 1 : ℕ) : ℤ)) * x ^ (-1 : ℤ)) := by
              rw [zpow_add₀ hx]
      have hz3 : x⁻¹ * x ^ (-(n : ℤ)) = x ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hx]
        congr 1
        omega
      rw [pow_succ (-1 : ℝ) n]
      calc x⁻¹ * ((-1 : ℝ) ^ n * (-(n : ℝ) * x ^ (-(n : ℤ) - 1) * modifiedSphericalBesselK n x +
              x ^ (-(n : ℤ)) * ((n : ℝ) / x * modifiedSphericalBesselK n x -
                modifiedSphericalBesselK (n + 1) x)))
          = (-1 : ℝ) ^ n * (-(n : ℝ) * (x⁻¹ * x ^ (-(n : ℤ) - 1)) * modifiedSphericalBesselK n x +
              x⁻¹ * (x ^ (-(n : ℤ)) * ((n : ℝ) / x)) * modifiedSphericalBesselK n x -
              (x⁻¹ * x ^ (-(n : ℤ))) * modifiedSphericalBesselK (n + 1) x) := by ring
        _ = (-1 : ℝ) ^ n * (-1) * x ^ (-((n + 1 : ℕ) : ℤ)) *
              modifiedSphericalBesselK (n + 1) x := by
            rw [hz1, hz2, hz3]
            ring

/-- **Rayleigh's Formula for `k_n(x)`** (`arXiv:2207.00707v4`, Section 5, L1179):
for all `n : ℕ` and `x ≠ 0`, `k_n(x) = (-x)^n (x⁻¹ d/dx)^n (e^{-x}/x)`. -/
theorem modifiedSphericalBesselK_eq_rayleigh (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselK n x =
      (-x) ^ n * sphericalDerivOp n (fun t ↦ Real.exp (-t) / t) x := by
  rw [sphericalDerivOp_exp_div n hx, neg_eq_neg_one_mul x, mul_pow, zpow_neg, zpow_natCast]
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hxpow : x ^ n ≠ 0 := pow_ne_zero n hx
  calc modifiedSphericalBesselK n x
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x ^ n * (x ^ n)⁻¹) *
          modifiedSphericalBesselK n x := by
          rw [h1, mul_inv_cancel₀ hxpow, one_mul, one_mul]
    _ = (-1 : ℝ) ^ n * x ^ n *
          ((-1 : ℝ) ^ n * (x ^ n)⁻¹ * modifiedSphericalBesselK n x) := by ring

/-! ### Branch structure and monotonicity on `(0, ∞)` -/

/-- For every `n : ℕ` and `x > 0`, `q_n(x) > 0`. -/
theorem evalLaurentReal_modifiedSphericalBesselKPoly_pos :
    ∀ (n : ℕ) {x : ℝ}, 0 < x → 0 < evalLaurentReal (modifiedSphericalBesselKPoly n) x
  | 0, x, hx => by
      rw [modifiedSphericalBesselKPoly_zero, evalLaurentReal_T, zpow_neg_one]
      exact inv_pos.mpr hx
  | 1, x, hx => by
      rw [modifiedSphericalBesselKPoly_one, evalLaurentReal_add, evalLaurentReal_T,
        evalLaurentReal_T, show (-2 : ℤ) = -((1 + 1 : ℕ) : ℤ) by norm_num, zpow_neg,
        zpow_natCast, zpow_neg_one]
      exact add_pos (inv_pos.mpr (sq_pos_of_pos hx)) (inv_pos.mpr hx)
  | n + 2, x, hx => by
      rw [modifiedSphericalBesselKPoly_add_two, evalLaurentReal_add, evalLaurentReal_C_mul,
        evalLaurentReal_T_neg_one_mul _ hx.ne']
      push_cast
      have h0 := evalLaurentReal_modifiedSphericalBesselKPoly_pos n hx
      have h1 := evalLaurentReal_modifiedSphericalBesselKPoly_pos (n + 1) hx
      have hc : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
      exact add_pos h0 (mul_pos hc (mul_pos (inv_pos.mpr hx) h1))

/-- For every `n : ℕ` and `x > 0`, `k_n(x) > 0`. -/
theorem modifiedSphericalBesselK_pos_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < modifiedSphericalBesselK n x :=
  mul_pos (evalLaurentReal_modifiedSphericalBesselKPoly_pos n hx) (Real.exp_pos (-x))

/-- For every `n : ℕ` and `x > 0`, `deriv (modifiedSphericalBesselK n) x < 0`. -/
theorem deriv_modifiedSphericalBesselK_neg_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (modifiedSphericalBesselK n) x < 0 := by
  rcases n with _ | m
  · rw [deriv_modifiedSphericalBesselK 0 hx.ne']
    simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub, neg_lt_zero]
    exact modifiedSphericalBesselK_pos_of_pos 1 hx
  · rw [deriv_modifiedSphericalBesselK_succ m hx.ne']
    have h1 := modifiedSphericalBesselK_pos_of_pos (m + 1) hx
    have h0 := modifiedSphericalBesselK_pos_of_pos m hx
    have hc : (0 : ℝ) < ((m : ℝ) + 2) / x := by positivity
    linarith [mul_pos hc h1]

/-- For every `n : ℕ`, `modifiedSphericalBesselK n` is strictly decreasing on `(0, ∞)`
(branch `b = 1`). -/
theorem modifiedSphericalBesselK_strictAntiOn_Ioi (n : ℕ) :
    StrictAntiOn (modifiedSphericalBesselK n) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · intro x hx
    have hx' : x ≠ 0 := (mem_Ioi.mp hx).ne'
    exact (hasDerivAt_modifiedSphericalBesselK n hx').continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact deriv_modifiedSphericalBesselK_neg_of_pos n hx

/-! ### Correspondence between `inverse_b(k_0)` and Lambert `W_0, W_{-1}` (Eqs. 19–21) -/

private lemma inv_lt_inv_of_neg' {a b : ℝ} (hb : b < 0) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have h1 : (-a)⁻¹ < (-b)⁻¹ := inv_strictAnti₀ (neg_pos.mpr hb) (neg_lt_neg hab)
  rw [inv_neg, inv_neg] at h1
  linarith

private lemma inv_le_inv_of_neg' {a b : ℝ} (hb : b < 0) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (inv_lt_inv_of_neg' hb hlt).le

private lemma k0_eq_iff_mul_exp {x y : ℝ} :
    modifiedSphericalBesselK 0 x = y ↔ x * Real.exp x = y⁻¹ := by
  rw [modifiedSphericalBesselK_zero_eq, one_div]
  have h1 : x⁻¹ * Real.exp (-x) = (x * Real.exp x)⁻¹ := by
    rw [mul_inv, Real.exp_neg]
  rw [h1]
  constructor
  · intro h
    have hinv := congrArg Inv.inv h
    rwa [inv_inv] at hinv
  · intro h
    rw [h, inv_inv]

/-- **Equation (19)**: for `y > 0`, branch `b = 1` of the inverse of
`k_0` on `(0, ∞)` equals `W_0(1 / y)`. -/
theorem branchInverse_k0_Ioi_eq_lambertW {y : ℝ} (hy : 0 < y) :
    branchInverse (modifiedSphericalBesselK 0) (Ioi 0) y = Real.lambertW (y⁻¹) := by
  have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
  have hmem : Real.lambertW (y⁻¹) ∈ Ioi (0 : ℝ) := Real.lambertW_pos hyinv
  have heq : modifiedSphericalBesselK 0 (Real.lambertW (y⁻¹)) = y := by
    rw [k0_eq_iff_mul_exp]
    exact Real.lambertW_mul_exp ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hyinv.le)
  exact (branchInverse_eq_iff_of_strictAntiOn (modifiedSphericalBesselK_strictAntiOn_Ioi 0)
    ⟨_, hmem, heq⟩ hmem).mpr heq

/-- Branch `b = 0` of `k_0` on `[-1, 0)` is strictly decreasing. -/
theorem k0_strictAntiOn_Ico :
    StrictAntiOn (modifiedSphericalBesselK 0) (Ico (-1) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico (-1) 0) ?_ fun x hx ↦ ?_
  · intro x hx
    exact (hasDerivAt_modifiedSphericalBesselK 0 hx.2.ne).continuousAt.continuousWithinAt
  · rw [interior_Ico] at hx
    rw [deriv_modifiedSphericalBesselK 0 hx.2.ne, modifiedSphericalBesselK_one_eq]
    simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub]
    have hx2 : 0 < x ^ 2 := sq_pos_of_neg hx.2
    have hpos : 0 < 1 / x ^ 2 + 1 / x := by
      rw [div_add_div _ _ hx2.ne' hx.2.ne]
      exact div_pos_of_neg_of_neg (by nlinarith [hx.1, hx.2]) (mul_neg_of_pos_of_neg hx2 hx.2)
    have hprod : 0 < (1 / x ^ 2 + 1 / x) * Real.exp (-x) :=
      mul_pos hpos (Real.exp_pos (-x))
    linarith

/-- Branch `b = -1` of `k_0` on `(-∞, -1)` is strictly increasing. -/
theorem k0_strictMonoOn_Iio :
    StrictMonoOn (modifiedSphericalBesselK 0) (Iio (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio (-1)) ?_ fun x hx ↦ ?_
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [mem_Iio.mp hx]
    exact (hasDerivAt_modifiedSphericalBesselK 0 hx0).continuousAt.continuousWithinAt
  · rw [interior_Iio] at hx
    have hxlt : x < -1 := mem_Iio.mp hx
    have hx0 : x < 0 := by linarith
    rw [deriv_modifiedSphericalBesselK 0 hx0.ne, modifiedSphericalBesselK_one_eq]
    simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub, neg_pos]
    have hx2 : 0 < x ^ 2 := sq_pos_of_neg hx0
    have hmul : x ^ 2 * x < 0 := mul_neg_of_pos_of_neg hx2 hx0
    have hfrac : 1 / x ^ 2 + 1 / x < 0 := by
      rw [div_add_div _ _ hx2.ne' hx0.ne, div_lt_iff_of_neg hmul]
      nlinarith
    exact mul_neg_of_neg_of_pos hfrac (Real.exp_pos (-x))

/-- **Equation (20)**: for `y ≤ -e`, branch `b = 0` of the inverse of
`k_0` on `[-1, 0)` equals `W_0(1 / y)`. -/
theorem branchInverse_k0_Ico_eq_lambertW {y : ℝ} (hy : y ≤ -Real.exp 1) :
    branchInverse (modifiedSphericalBesselK 0) (Ico (-1) 0) y = Real.lambertW (y⁻¹) := by
  have hyneg : y < 0 := lt_of_le_of_lt hy (neg_lt_zero.mpr (Real.exp_pos 1))
  have hyinv_neg : y⁻¹ < 0 := inv_lt_zero.mpr hyneg
  have hyinv_ge : -Real.exp (-1) ≤ y⁻¹ := by
    have he : -Real.exp (-1) = (-Real.exp 1)⁻¹ := by
      rw [Real.exp_neg 1, neg_inv]
    rw [he]
    exact inv_le_inv_of_neg' (neg_lt_zero.mpr (Real.exp_pos 1)) hy
  have hW_ge : -1 ≤ Real.lambertW (y⁻¹) := Real.lambertW_ge_neg_one hyinv_ge
  have hW_neg : Real.lambertW (y⁻¹) < 0 := by
    by_contra! hnonneg
    have hyinv_nonneg : 0 ≤ y⁻¹ := (Real.lambertW_nonneg_iff hyinv_ge).mp hnonneg
    linarith
  have hmem : Real.lambertW (y⁻¹) ∈ Ico (-1 : ℝ) 0 := ⟨hW_ge, hW_neg⟩
  have heq : modifiedSphericalBesselK 0 (Real.lambertW (y⁻¹)) = y := by
    rw [k0_eq_iff_mul_exp]
    exact Real.lambertW_mul_exp hyinv_ge
  exact (branchInverse_eq_iff_of_strictAntiOn k0_strictAntiOn_Ico ⟨_, hmem, heq⟩ hmem).mpr heq

/-- **Equation (21)**: for `y < -e`, branch `b = -1` of the inverse
of `k_0` on `(-∞, -1)` equals `W_{-1}(1 / y)`. -/
theorem branchInverse_k0_Iio_eq_lambertWNeg {y : ℝ} (hy : y < -Real.exp 1) :
    branchInverse (modifiedSphericalBesselK 0) (Iio (-1)) y = Real.lambertWNeg (y⁻¹) := by
  have hyneg : y < 0 := lt_trans hy (neg_lt_zero.mpr (Real.exp_pos 1))
  have hyinv_neg : y⁻¹ < 0 := inv_lt_zero.mpr hyneg
  have hyinv_gt : -Real.exp (-1) < y⁻¹ := by
    have he : -Real.exp (-1) = (-Real.exp 1)⁻¹ := by
      rw [Real.exp_neg 1, neg_inv]
    rw [he]
    exact inv_lt_inv_of_neg' (neg_lt_zero.mpr (Real.exp_pos 1)) hy
  have hW_lt : Real.lambertWNeg (y⁻¹) < -1 := Real.lambertWNeg_lt_neg_one hyinv_gt hyinv_neg
  have hmem : Real.lambertWNeg (y⁻¹) ∈ Iio (-1 : ℝ) := hW_lt
  have heq : modifiedSphericalBesselK 0 (Real.lambertWNeg (y⁻¹)) = y := by
    rw [k0_eq_iff_mul_exp]
    exact Real.lambertWNeg_mul_exp hyinv_gt.le hyinv_neg
  exact (branchInverse_eq_iff_of_strictMonoOn k0_strictMonoOn_Iio ⟨_, hmem, heq⟩ hmem).mpr heq

/-- **Display at L1279–1284 (positive regime)**: for `x > 0`, `W_0(x) = inverse_1(k_0)(1 / x)`. -/
theorem lambertW_eq_branchInverse_k0_of_pos {x : ℝ} (hx : 0 < x) :
    Real.lambertW x = branchInverse (modifiedSphericalBesselK 0) (Ioi 0) x⁻¹ := by
  rw [branchInverse_k0_Ioi_eq_lambertW (inv_pos.mpr hx), inv_inv]

/-- **Display at L1279–1284 (negative regime)**: for `-e⁻¹ ≤ x < 0`,
`W_0(x) = inverse_0(k_0)(1 / x)`. -/
theorem lambertW_eq_branchInverse_k0_of_neg {x : ℝ}
    (hx₁ : -Real.exp (-1) ≤ x) (hx₂ : x < 0) :
    Real.lambertW x = branchInverse (modifiedSphericalBesselK 0) (Ico (-1) 0) x⁻¹ := by
  have hxinv_le : x⁻¹ ≤ -Real.exp 1 := by
    have he : -Real.exp 1 = (-Real.exp (-1))⁻¹ := by
      rw [Real.exp_neg 1, neg_inv, inv_inv]
    rw [he]
    exact inv_le_inv_of_neg' hx₂ hx₁
  rw [branchInverse_k0_Ico_eq_lambertW hxinv_le, inv_inv]

/-- **Display at L1286–1288**: for `-e⁻¹ < x < 0`, `W_{-1}(x) = inverse_{-1}(k_0)(1 / x)`. -/
theorem lambertWNeg_eq_branchInverse_k0 {x : ℝ}
    (hx₁ : -Real.exp (-1) < x) (hx₂ : x < 0) :
    Real.lambertWNeg x = branchInverse (modifiedSphericalBesselK 0) (Iio (-1)) x⁻¹ := by
  have hxinv_lt : x⁻¹ < -Real.exp 1 := by
    have he : -Real.exp 1 = (-Real.exp (-1))⁻¹ := by
      rw [Real.exp_neg 1, neg_inv, inv_inv]
    rw [he]
    exact inv_lt_inv_of_neg' hx₂ hx₁
  rw [branchInverse_k0_Iio_eq_lambertWNeg hxinv_lt, inv_inv]

/-! ### Proposition 4 -/

/-- **Proposition 4 (, Eq. 22)**: for every `n : ℕ` and `x, c₀ : ℝ`,
the strict Laurent exponential equation `q_n(x) e^{-x} = c₀` is equivalent to `k_n(x) = c₀`. -/
theorem prop4_modifiedSphericalBesselK_eq_iff (n : ℕ) (x c₀ : ℝ) :
    evalLaurentReal (modifiedSphericalBesselKPoly n) x * Real.exp (-x) = c₀ ↔
      modifiedSphericalBesselK n x = c₀ :=
  Iff.rfl

/-- **Proposition 4 branch solution characterization**: on any branch
partition `I : ℤ → Set ℝ` covering `ℝ \ {0}` on which `k_n` is injective on each branch, the
nonzero real solutions to `q_n(x) e^{-x} = c₀` are
`branchInverse (modifiedSphericalBesselK n) (I b) c₀` for those branches `b` whose range contains
`c₀`. -/
theorem prop4_branch_solutions (n : ℕ) {I : ℤ → Set ℝ}
    (hcov : {x : ℝ | x ≠ 0} ⊆ ⋃ b : ℤ, I b)
    (hinj : ∀ b : ℤ, Set.InjOn (modifiedSphericalBesselK n) (I b))
    {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (modifiedSphericalBesselKPoly n) x * Real.exp (-x) = c₀ ↔
      ∃ b : ℤ, c₀ ∈ modifiedSphericalBesselK n '' I b ∧
        x = branchInverse (modifiedSphericalBesselK n) (I b) c₀ := by
  rw [prop4_modifiedSphericalBesselK_eq_iff]
  exact mem_domain_and_eq_iff_exists_branch hcov hinj hx

end Papers.arxiv_2207_00707
