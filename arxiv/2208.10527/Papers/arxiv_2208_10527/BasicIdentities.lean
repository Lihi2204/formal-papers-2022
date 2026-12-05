module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10527.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Symmetric Tetranacci Polynomials: Generating Function, Symmetries, and Wave Form

Develops the fundamental identities for symmetric Tetranacci polynomials over commutative rings,
fields, and `ℂ`: the formal power-series and convergent rational generating function, inversion
symmetries and single-sequence reductions among the four basic Tetranacci sequences, reflection
expansions, and the exponential and trigonometric plane-wave representation in the non-degenerate
regime.

## Main declarations

- `symTetranacciGenFun`: formal power series `∑' n, symTetranacci ζ η gNeg2 gNeg1 g0 g1 n * X^n`.
- `symTetranacciGenFun_charPoly_mul`, `symTetranacciGenFun_charPoly_mul_grouped`: exact
  polynomial product identity for the generating function.
- `symTetranacci_tsum_eq_div`: rational evaluation of the convergent generating series.
- `basicTetranacci_one_eq_neg_two`, `basicTetranacci_zero_eq_neg_one`,
  `basicTetranacci_neg_two_eq_one`, `basicTetranacci_neg_one_eq_zero`: index-inversion identities.
- `basicTetranacci_neg_two_neg`, `basicTetranacci_neg_one_eq`, `basicTetranacci_zero_eq`,
  `basicTetranacci_one_eq`: parity of `T_{-2}` and reductions of `T_{-1}, T_0, T_1` to `T_{-2}`.
- `IsSymTetranacci.reflect_eq_sum_basicTetranacci`, `IsSymTetranacci.reflect_eq_self`: reflected
  basis expansion and self-symmetry under symmetric initial data.
- `isSymTetranacci_zpow_iff_quad`, `IsSymTetranacci.existsUnique_exp_form`: characteristic
  equation and unique exponential-basis expansion over a field.
- `IsSymTetranacci.existsUnique_wave_of_two_cos`, `IsSymTetranacci.exists_wave_form`: complex
  plane-wave representation via trigonometric wavevectors.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`, Section 2):
  - Proposition 1 (`equation: generating function`, eq. (6)): `symTetranacciGenFun`,
    `symTetranacciGenFun_charPoly_mul`, `symTetranacciGenFun_charPoly_mul_grouped`,
    `symTetranacci_tsum_eq_div`.
  - Lemma 2.1 (`lemma: inversion relation of Tij`, eqs. (11a)–(11d)):
    `basicTetranacci_one_eq_neg_two`,
    `basicTetranacci_zero_eq_neg_one`, `basicTetranacci_neg_two_eq_one`,
    `basicTetranacci_neg_one_eq_zero`.
  - Lemma 2.2 (`lemma: further interconnection of the basic Tetranacci polynomials`,
    eqs. (14a)–(14d)):
    `basicTetranacci_neg_two_neg`, `basicTetranacci_neg_one_eq`, `basicTetranacci_zero_eq`,
    `basicTetranacci_one_eq`.
  - Eq. (20) (`Tetranacci.tex` L333–338): `IsSymTetranacci.reflect_eq_sum_basicTetranacci`,
    `IsSymTetranacci.reflect_eq_self`.
  - Lemma 2.3 (`lemma: exponential form for tetranaccis`, eqs. (21)–(25)):
    `isSymTetranacci_zpow_iff`, `charEq_iff_quad`, `IsSymTetranacci.existsUnique_exp_form`,
    `IsSymTetranacci.existsUnique_wave_of_two_cos`, `IsSymTetranacci.exists_wave_form`.

## Formalization Notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2208_10527

section GeneratingFunction

variable {R : Type*} [CommRing R]

/-- Formal power-series generating function of the nonnegative-index terms of a symmetric
Tetranacci sequence. -/
def symTetranacciGenFun (ζ η gNeg2 gNeg1 g0 g1 : R) : PowerSeries R :=
  PowerSeries.mk fun n : ℕ ↦ symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ)

theorem symTetranacciGenFun_def (ζ η gNeg2 gNeg1 g0 g1 : R) :
    symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1 =
      PowerSeries.mk fun n : ℕ ↦ symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) := by
  rw [symTetranacciGenFun]

@[simp]
theorem symTetranacciGenFun_coeff (ζ η gNeg2 gNeg1 g0 g1 : R) (n : ℕ) :
    PowerSeries.coeff n (symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1) =
      symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) := by
  rw [symTetranacciGenFun_def, PowerSeries.coeff_mk]

private theorem coeff_X_pow_mul (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if n < k then 0 else PowerSeries.coeff (n - k) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ m => rw [PowerSeries.coeff_succ_X_mul, ih m]; simp

/-- Exact formal power-series relation for `symTetranacciGenFun`, expanded by monomial degree. -/
theorem symTetranacciGenFun_charPoly_mul (ζ η gNeg2 gNeg1 g0 g1 : R) :
    (1 - PowerSeries.C η * PowerSeries.X - PowerSeries.C ζ * PowerSeries.X ^ 2 -
        PowerSeries.C η * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
        symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1 =
      PowerSeries.C g0 + PowerSeries.C (g1 - η * g0) * PowerSeries.X +
        PowerSeries.C (η * gNeg1 - gNeg2) * PowerSeries.X ^ 2 -
        PowerSeries.C gNeg1 * PowerSeries.X ^ 3 := by
  ext n
  have hlhs : (1 - PowerSeries.C η * PowerSeries.X - PowerSeries.C ζ * PowerSeries.X ^ 2 -
        PowerSeries.C η * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
      symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1 =
      symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1 -
        PowerSeries.C η * (PowerSeries.X ^ 1 * symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1) -
        PowerSeries.C ζ * (PowerSeries.X ^ 2 * symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1) -
        PowerSeries.C η * (PowerSeries.X ^ 3 * symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1) +
        PowerSeries.X ^ 4 * symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1 := by
    ring
  rw [hlhs, show PowerSeries.C (g1 - η * g0) * (PowerSeries.X : PowerSeries R) =
      PowerSeries.C (g1 - η * g0) * PowerSeries.X ^ 1 by ring]
  simp only [LinearMap.map_add, LinearMap.map_sub, PowerSeries.coeff_C_mul, coeff_X_pow_mul,
    symTetranacciGenFun_coeff, PowerSeries.coeff_C, PowerSeries.coeff_X_pow]
  rcases lt_or_ge n 4 with hn | hn
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [symTetranacci_zero]
    · simp [symTetranacci_zero, symTetranacci_one]
    · simp [symTetranacci_zero, symTetranacci_one, symTetranacci_two]; ring
    · simp [symTetranacci_zero, symTetranacci_one, symTetranacci_two, symTetranacci_three]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
    have hrec := symTetranacci_add_two ζ η gNeg2 gNeg1 g0 g1 ((k : ℤ) + 2)
    simp only [show ¬(k + 4 < 1) by omega, show ¬(k + 4 < 2) by omega,
      show ¬(k + 4 < 3) by omega, show ¬(k + 4 < 4) by omega, ↓reduceIte,
      show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega,
      show k + 4 ≠ 3 by omega, show k + 4 - 1 = k + 3 by omega,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega]
    push_cast at hrec ⊢
    rw [show ((k : ℤ) + 2 + 2) = (k : ℤ) + 4 by ring,
      show ((k : ℤ) + 2 - 2) = (k : ℤ) by ring,
      show ((k : ℤ) + 2 + 1) = (k : ℤ) + 3 by ring,
      show ((k : ℤ) + 2 - 1) = (k : ℤ) + 1 by ring] at hrec
    linear_combination hrec

/-- Exact formal power-series relation for `symTetranacciGenFun`, with initial values grouped. -/
theorem symTetranacciGenFun_charPoly_mul_grouped (ζ η gNeg2 gNeg1 g0 g1 : R) :
    (1 - PowerSeries.C η * PowerSeries.X - PowerSeries.C ζ * PowerSeries.X ^ 2 -
        PowerSeries.C η * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
        symTetranacciGenFun ζ η gNeg2 gNeg1 g0 g1 =
      PowerSeries.C g1 * PowerSeries.X +
        PowerSeries.C g0 * (1 - PowerSeries.C η * PowerSeries.X) +
        PowerSeries.C gNeg1 * (PowerSeries.C η * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) -
        PowerSeries.C gNeg2 * PowerSeries.X ^ 2 := by
  rw [symTetranacciGenFun_charPoly_mul]
  simp only [map_sub, map_mul]
  ring

/-- Exact formal power-series relation for any symmetric Tetranacci sequence. -/
theorem IsSymTetranacci.genFun_charPoly_mul {ζ η : R} {ξ : ℤ → R}
    (hξ : IsSymTetranacci ζ η ξ) :
    (1 - PowerSeries.C η * PowerSeries.X - PowerSeries.C ζ * PowerSeries.X ^ 2 -
        PowerSeries.C η * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
        (PowerSeries.mk fun n : ℕ ↦ ξ (n : ℤ)) =
      PowerSeries.C (ξ 1) * PowerSeries.X +
        PowerSeries.C (ξ 0) * (1 - PowerSeries.C η * PowerSeries.X) +
        PowerSeries.C (ξ (-1)) * (PowerSeries.C η * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) -
        PowerSeries.C (ξ (-2)) * PowerSeries.X ^ 2 := by
  have heq : (PowerSeries.mk fun n : ℕ ↦ ξ (n : ℤ)) =
      symTetranacciGenFun ζ η (ξ (-2)) (ξ (-1)) (ξ 0) (ξ 1) := by
    rw [symTetranacciGenFun_def]; congr 1; funext n; exact hξ.eq_symTetranacci n
  rw [heq, symTetranacciGenFun_charPoly_mul_grouped]

/-- Convergent series product identity for `symTetranacci` in any Hausdorff topological ring. -/
theorem symTetranacci_tsum_mul {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (ζ η gNeg2 gNeg1 g0 g1 t : A)
    (hsum : Summable fun n : ℕ ↦ symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) * t ^ n) :
    (1 - η * t - ζ * t ^ 2 - η * t ^ 3 + t ^ 4) *
        ∑' n : ℕ, symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) * t ^ n =
      g1 * t + g0 * (1 - η * t) + gNeg1 * (η * t ^ 2 - t ^ 3) - gNeg2 * t ^ 2 := by
  let f : ℕ → A := fun n ↦ symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) * t ^ n
  have hts : ∀ (c : A) (m : ℕ), c * ∑' n, f n =
      c * (∑ k ∈ Finset.range m, f k) + ∑' n, c * f (n + m) := fun c m ↦ by
    rw [← hsum.sum_add_tsum_nat_add m, mul_add,
      ← ((summable_nat_add_iff m).mpr hsum).tsum_mul_left]
  have hs : ∀ (c : A) (m : ℕ), Summable fun n ↦ c * f (n + m) :=
    fun c m ↦ ((summable_nat_add_iff m).mpr hsum).mul_left c
  have hcomb :
      ∑' n, (1 : A) * f (n + 4) - ∑' n, (η * t) * f (n + 3) - ∑' n, (ζ * t ^ 2) * f (n + 2) -
        ∑' n, (η * t ^ 3) * f (n + 1) + ∑' n, t ^ 4 * f (n + 0) = 0 := by
    have ha1 := (hs 1 4).sub (hs (η * t) 3)
    have ha2 := ha1.sub (hs (ζ * t ^ 2) 2)
    have ha3 := ha2.sub (hs (η * t ^ 3) 1)
    rw [← (hs 1 4).tsum_sub (hs (η * t) 3), ← ha1.tsum_sub (hs (ζ * t ^ 2) 2),
      ← ha2.tsum_sub (hs (η * t ^ 3) 1), ← ha3.tsum_add (hs (t ^ 4) 0)]
    have hzero : (fun n : ℕ ↦
        (1 : A) * f (n + 4) - (η * t) * f (n + 3) - (ζ * t ^ 2) * f (n + 2) -
          (η * t ^ 3) * f (n + 1) + t ^ 4 * f (n + 0)) = fun _ ↦ 0 := by
      funext n
      have hrec := symTetranacci_add_two ζ η gNeg2 gNeg1 g0 g1 ((n : ℤ) + 2)
      rw [show ((n : ℤ) + 2 + 2) = (n : ℤ) + 4 by ring,
        show ((n : ℤ) + 2 - 2) = (n : ℤ) by ring,
        show ((n : ℤ) + 2 + 1) = (n : ℤ) + 3 by ring,
        show ((n : ℤ) + 2 - 1) = (n : ℤ) + 1 by ring] at hrec
      dsimp only [f]; simp only [add_zero]; push_cast
      rw [show t ^ (n + 4) = t ^ 4 * t ^ n by ring, show t ^ (n + 3) = t ^ 3 * t ^ n by ring,
        show t ^ (n + 2) = t ^ 2 * t ^ n by ring, show t ^ (n + 1) = t * t ^ n by ring]
      linear_combination t ^ (n + 4) * hrec
    rw [hzero, tsum_zero]
  have hsplit : (1 - η * t - ζ * t ^ 2 - η * t ^ 3 + t ^ 4) * ∑' n, f n =
      (1 : A) * ∑' n, f n - (η * t) * ∑' n, f n - (ζ * t ^ 2) * ∑' n, f n -
        (η * t ^ 3) * ∑' n, f n + t ^ 4 * ∑' n, f n := by ring
  rw [show (∑' n : ℕ, symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) * t ^ n) = ∑' n, f n from rfl,
    hsplit, hts 1 4, hts (η * t) 3, hts (ζ * t ^ 2) 2, hts (η * t ^ 3) 1, hts (t ^ 4) 0]
  have hfin : ∀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : A,
      (a₁ + b₁) - (a₂ + b₂) - (a₃ + b₃) - (a₄ + b₄) + (a₅ + b₅) =
        (a₁ - a₂ - a₃ - a₄ + a₅) + (b₁ - b₂ - b₃ - b₄ + b₅) := fun _ _ _ _ _ _ _ _ _ _ ↦ by
    ring
  rw [hfin, hcomb, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, Nat.cast_zero,
    pow_zero, mul_one, symTetranacci_zero, Nat.cast_one, pow_one, symTetranacci_one,
    Nat.cast_ofNat, symTetranacci_two, symTetranacci_three]
  ring

/-- Rational closed form for the convergent generating series of `symTetranacci` in any
Hausdorff topological field (in particular `ℂ`). -/
theorem symTetranacci_tsum_eq_div {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] (ζ η gNeg2 gNeg1 g0 g1 t : K)
    (hden : 1 - η * t - ζ * t ^ 2 - η * t ^ 3 + t ^ 4 ≠ 0)
    (hsum : Summable fun n : ℕ ↦ symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) * t ^ n) :
    ∑' n : ℕ, symTetranacci ζ η gNeg2 gNeg1 g0 g1 (n : ℤ) * t ^ n =
      (g1 * t + g0 * (1 - η * t) + gNeg1 * (η * t ^ 2 - t ^ 3) - gNeg2 * t ^ 2) /
        (1 - η * t - ζ * t ^ 2 - η * t ^ 3 + t ^ 4) :=
  eq_div_of_mul_eq hden <| by
    rw [mul_comm]
    exact symTetranacci_tsum_mul ζ η gNeg2 gNeg1 g0 g1 t hsum

/-- Rational closed form for the convergent generating series of any `IsSymTetranacci` sequence
in any Hausdorff topological field (in particular `ℂ`). -/
theorem IsSymTetranacci.tsum_eq_div {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] {ζ η : K} {ξ : ℤ → K} (hξ : IsSymTetranacci ζ η ξ)
    (t : K) (hden : 1 - η * t - ζ * t ^ 2 - η * t ^ 3 + t ^ 4 ≠ 0)
    (hsum : Summable fun n : ℕ ↦ ξ (n : ℤ) * t ^ n) :
    ∑' n : ℕ, ξ (n : ℤ) * t ^ n =
      (ξ 1 * t + ξ 0 * (1 - η * t) + ξ (-1) * (η * t ^ 2 - t ^ 3) - ξ (-2) * t ^ 2) /
        (1 - η * t - ζ * t ^ 2 - η * t ^ 3 + t ^ 4) := by
  have heq : (fun n : ℕ ↦ ξ (n : ℤ) * t ^ n) =
      fun n : ℕ ↦ symTetranacci ζ η (ξ (-2)) (ξ (-1)) (ξ 0) (ξ 1) (n : ℤ) * t ^ n := by
    funext n; rw [hξ.eq_symTetranacci n]
  rw [heq] at hsum ⊢
  exact symTetranacci_tsum_eq_div ζ η (ξ (-2)) (ξ (-1)) (ξ 0) (ξ 1) t hden hsum

end GeneratingFunction

section BasicSymmetries

variable {R : Type*} [CommRing R]

/-- Inversion relation `T_1(j) = T_{-2}(-1 - j)` for all `j : ℤ`. -/
theorem basicTetranacci_one_eq_neg_two (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η 1 j = basicTetranacci ζ η (-2) (-1 - j) := by
  refine (basicTetranacci_isSymTetranacci ζ η 1).eq_of_eq_init
    ((basicTetranacci_isSymTetranacci ζ η (-2)).reflect (-1)) ?_ ?_ ?_ ?_ j <;>
    simp

/-- Inversion relation `T_0(j) = T_{-1}(-1 - j)` for all `j : ℤ`. -/
theorem basicTetranacci_zero_eq_neg_one (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η 0 j = basicTetranacci ζ η (-1) (-1 - j) := by
  refine (basicTetranacci_isSymTetranacci ζ η 0).eq_of_eq_init
    ((basicTetranacci_isSymTetranacci ζ η (-1)).reflect (-1)) ?_ ?_ ?_ ?_ j <;>
    simp

/-- Inversion relation `T_{-2}(j) = T_1(-1 - j)` for all `j : ℤ`. -/
theorem basicTetranacci_neg_two_eq_one (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η (-2) j = basicTetranacci ζ η 1 (-1 - j) := by
  simpa [sub_sub_cancel] using (basicTetranacci_one_eq_neg_two ζ η (-1 - j)).symm

/-- Inversion relation `T_{-1}(j) = T_0(-1 - j)` for all `j : ℤ`. -/
theorem basicTetranacci_neg_one_eq_zero (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η (-1) j = basicTetranacci ζ η 0 (-1 - j) := by
  simpa [sub_sub_cancel] using (basicTetranacci_zero_eq_neg_one ζ η (-1 - j)).symm

/-- Odd parity of `T_{-2}`: `T_{-2}(-j) = -T_{-2}(j)` for all `j : ℤ`. -/
theorem basicTetranacci_neg_two_neg (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η (-2) (-j) = -basicTetranacci ζ η (-2) j := by
  have h1 : IsSymTetranacci ζ η (fun k : ℤ ↦ basicTetranacci ζ η (-2) (-k)) := by
    simpa [zero_sub] using (basicTetranacci_isSymTetranacci ζ η (-2)).reflect 0
  have h2 : IsSymTetranacci ζ η (fun k : ℤ ↦ -basicTetranacci ζ η (-2) k) :=
    (basicTetranacci_isSymTetranacci ζ η (-2)).neg
  have htwo := (basicTetranacci_two ζ η).1
  refine h1.eq_of_eq_init h2 (by simp [htwo]) (by simp) (by simp) (by simp) j

/-- Value of `T_{-2}` at index `3`: `T_{-2}(3) = -η`. -/
theorem basicTetranacci_neg_two_three (ζ η : R) :
    basicTetranacci ζ η (-2) 3 = -η := by
  have h := basicTetranacci_neg_two_neg ζ η (-3)
  simp only [neg_neg] at h
  rw [h, (basicTetranacci_neg_three ζ η).1]

/-- Reduction of `T_{-1}` in terms of `T_{-2}`:
`T_{-1}(j) = T_{-2}(j - 1) - η * T_{-2}(j)`. -/
theorem basicTetranacci_neg_one_eq (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η (-1) j =
      basicTetranacci ζ η (-2) (j - 1) - η * basicTetranacci ζ η (-2) j := by
  have hbase := basicTetranacci_isSymTetranacci ζ η (-2)
  have hrhs : IsSymTetranacci ζ η
      (fun k : ℤ ↦ basicTetranacci ζ η (-2) (k - 1) - η * basicTetranacci ζ η (-2) k) := by
    simpa [sub_eq_add_neg] using (hbase.shift (-1)).sub (hbase.smul η)
  have hm3 := (basicTetranacci_neg_three ζ η).1
  refine (basicTetranacci_isSymTetranacci ζ η (-1)).eq_of_eq_init hrhs
    (by simp [hm3]) (by simp) (by simp) (by simp) j

/-- Reduction of `T_0` in terms of `T_{-2}`:
`T_0(j) = η * T_{-2}(j + 1) - T_{-2}(j + 2)`. -/
theorem basicTetranacci_zero_eq (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η 0 j =
      η * basicTetranacci ζ η (-2) (j + 1) - basicTetranacci ζ η (-2) (j + 2) := by
  rw [basicTetranacci_zero_eq_neg_one, basicTetranacci_neg_one_eq,
    show (-1 - j : ℤ) - 1 = -(j + 2) by ring, show (-1 - j : ℤ) = -(j + 1) by ring,
    basicTetranacci_neg_two_neg, basicTetranacci_neg_two_neg]
  ring

/-- Reduction of `T_1` in terms of `T_{-2}`: `T_1(j) = -T_{-2}(j + 1)`. -/
theorem basicTetranacci_one_eq (ζ η : R) (j : ℤ) :
    basicTetranacci ζ η 1 j = -basicTetranacci ζ η (-2) (j + 1) := by
  rw [basicTetranacci_one_eq_neg_two, show (-1 - j : ℤ) = -(j + 1) by ring,
    basicTetranacci_neg_two_neg]

/-- Reflected expansion of any symmetric Tetranacci sequence in the basic basis. -/
theorem IsSymTetranacci.reflect_eq_sum_basicTetranacci {ζ η : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ η ξ) (j : ℤ) :
    ξ (-1 - j) =
      ξ (-2) * basicTetranacci ζ η 1 j + ξ (-1) * basicTetranacci ζ η 0 j +
        ξ 0 * basicTetranacci ζ η (-1) j + ξ 1 * basicTetranacci ζ η (-2) j := by
  rw [h.eq_sum_basicTetranacci (-1 - j), ← basicTetranacci_one_eq_neg_two,
    ← basicTetranacci_zero_eq_neg_one, ← basicTetranacci_neg_one_eq_zero,
    ← basicTetranacci_neg_two_eq_one]

/-- Self-reflection symmetry `ξ(-1 - j) = ξ(j)` when initial data satisfy
`ξ(-2) = ξ(1)` and `ξ(-1) = ξ(0)`. -/
theorem IsSymTetranacci.reflect_eq_self {ζ η : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ η ξ) (h1 : ξ (-2) = ξ 1) (h2 : ξ (-1) = ξ 0) (j : ℤ) :
    ξ (-1 - j) = ξ j := by
  rw [h.reflect_eq_sum_basicTetranacci j, h.eq_sum_basicTetranacci j, h1, h2]
  ring

end BasicSymmetries

section ExponentialAndWaveForm

section Vieta

variable {R : Type*} [CommRing R]

/-- Vieta's relations imply both roots `S₁, S₂` satisfy `S^2 - η S - ζ - 2 = 0`. -/
theorem vieta_quad_roots_eval {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) :
    S₁ ^ 2 - η * S₁ - ζ - 2 = 0 ∧ S₂ ^ 2 - η * S₂ - ζ - 2 = 0 :=
  ⟨by linear_combination S₁ * hadd - hmul, by linear_combination S₂ * hadd - hmul⟩

/-- Linear factorization of the reduced characteristic quadratic `X^2 - C η * X - C (ζ + 2)`. -/
theorem vieta_quad_poly {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) :
    (Polynomial.X - Polynomial.C S₁) * (Polynomial.X - Polynomial.C S₂) =
      Polynomial.X ^ 2 - Polynomial.C η * Polynomial.X - Polynomial.C (ζ + 2) := by
  have hmul' : ζ + 2 = -(S₁ * S₂) := by rw [hmul, neg_neg]
  rw [← hadd, hmul']
  simp only [map_add, map_mul, map_neg]
  ring

/-- Linear factorization of the reciprocal-root quadratic `X^2 - C S * X + 1`. -/
theorem pair_quad_poly {S rP rM : R} (hr_add : rP + rM = S) (hr_mul : rP * rM = 1) :
    (Polynomial.X - Polynomial.C rP) * (Polynomial.X - Polynomial.C rM) =
      Polynomial.X ^ 2 - Polynomial.C S * Polynomial.X + 1 := by
  rw [← hr_add, ← Polynomial.C_1, ← hr_mul]
  simp only [map_add, map_mul]
  ring

/-- Discriminant and `±2` boundary factors of the reduced quadratic `S^2 - η S - ζ - 2 = 0`. -/
theorem vieta_quad_factors {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) :
    (S₁ - S₂) ^ 2 = η ^ 2 + 4 * (ζ + 2) ∧
      (S₁ - 2) * (S₂ - 2) = 2 - 2 * η - ζ ∧
      (S₁ + 2) * (S₂ + 2) = 2 + 2 * η - ζ :=
  ⟨by linear_combination (S₁ + S₂ + η) * hadd - 4 * hmul,
    by linear_combination -2 * hadd + hmul,
    by linear_combination 2 * hadd + hmul⟩

end Vieta

section FieldExponential

variable {K : Type*} [Field K]

/-- For nonzero `r`, `r + r⁻¹ = S` is equivalent to the quadratic equation `r^2 - S r + 1 = 0`. -/
theorem add_inv_eq_iff_quad (S r : K) (hr : r ≠ 0) :
    r + r⁻¹ = S ↔ r ^ 2 - S * r + 1 = 0 := by
  have h : r ^ 2 - S * r + 1 = r * (r + r⁻¹ - S) + (1 - r * r⁻¹) := by ring
  rw [h, mul_inv_cancel₀ hr, sub_self, add_zero, mul_eq_zero, or_iff_right hr, sub_eq_zero]

/-- Power-law ansatz `j ↦ r^j` satisfies `IsSymTetranacci ζ η` iff `r` solves the Laurent
characteristic equation `r^2 + r⁻² - ζ - η (r + r⁻¹) = 0`. -/
theorem isSymTetranacci_zpow_iff (ζ η r : K) (hr : r ≠ 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ r ^ j) ↔
      r ^ 2 + (r⁻¹) ^ 2 - ζ - η * (r + r⁻¹) = 0 := by
  rw [isSymTetranacci_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [zero_add, zero_sub, zpow_zero, zpow_two, zpow_neg, zpow_one] at h0
    linear_combination h0
  · intro h j
    have hj2 : r ^ (j + 2) = r ^ j * r ^ 2 := by rw [zpow_add₀ hr, zpow_two, pow_two]
    have hjm2 : r ^ (j - 2) = r ^ j * (r⁻¹) ^ 2 := by
      rw [sub_eq_add_neg, zpow_add₀ hr, zpow_neg, zpow_two, inv_pow, pow_two]
    have hj1 : r ^ (j + 1) = r ^ j * r := by rw [zpow_add₀ hr, zpow_one]
    have hjm1 : r ^ (j - 1) = r ^ j * r⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hr, zpow_neg, zpow_one]
    rw [hj2, hjm2, hj1, hjm1]
    linear_combination r ^ j * h

/-- Equivalence between the Laurent characteristic equation and the reduced quadratic in
`S = r + r⁻¹`. -/
theorem charEq_iff_quad (ζ η r : K) (hr : r ≠ 0) :
    r ^ 2 + (r⁻¹) ^ 2 - ζ - η * (r + r⁻¹) = 0 ↔
      (r + r⁻¹) ^ 2 - η * (r + r⁻¹) - ζ - 2 = 0 := by
  have hsq : (r + r⁻¹) ^ 2 - η * (r + r⁻¹) - ζ - 2 =
      r ^ 2 + (r⁻¹) ^ 2 - ζ - η * (r + r⁻¹) + 2 * (r * r⁻¹ - 1) := by ring
  rw [hsq, mul_inv_cancel₀ hr, sub_self, mul_zero, add_zero]

/-- Power-law ansatz `j ↦ r^j` satisfies `IsSymTetranacci ζ η` iff `S = r + r⁻¹` solves
`S^2 - η S - ζ - 2 = 0`. -/
theorem isSymTetranacci_zpow_iff_quad (ζ η r : K) (hr : r ≠ 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ r ^ j) ↔
      (r + r⁻¹) ^ 2 - η * (r + r⁻¹) - ζ - 2 = 0 :=
  (isSymTetranacci_zpow_iff ζ η r hr).trans (charEq_iff_quad ζ η r hr)

private theorem isSymTetranacci_zpow_of_quad_pair {ζ η S : K} {rP rM : K}
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hr_add : rP + rM = S) (hr_mul : rP * rM = 1) :
    rP ≠ 0 ∧ rM ≠ 0 ∧
      IsSymTetranacci ζ η (fun j : ℤ ↦ rP ^ j) ∧
      IsSymTetranacci ζ η (fun j : ℤ ↦ rM ^ j) := by
  have hrP : rP ≠ 0 := left_ne_zero_of_mul_eq_one hr_mul
  have hrM : rM ≠ 0 := right_ne_zero_of_mul_eq_one hr_mul
  refine ⟨hrP, hrM, ?_, ?_⟩
  · rw [isSymTetranacci_zpow_iff_quad ζ η rP hrP, ← eq_inv_of_mul_eq_one_right hr_mul, hr_add]
    exact hS
  · rw [isSymTetranacci_zpow_iff_quad ζ η rM hrM, ← eq_inv_of_mul_eq_one_left hr_mul,
      add_comm, hr_add]
    exact hS

/-- Non-degeneracy (`S₁ ≠ S₂`, `S₁^2 ≠ 4`, `S₂^2 ≠ 4`) implies that the four characteristic roots
`rP1, rM1, rP2, rM2` are nonzero (`IsUnit`) and pairwise distinct. -/
theorem charRoots_ne_zero_and_injective {S₁ S₂ rP1 rM1 rP2 rM2 : K}
    (hS_ne : S₁ ≠ S₂) (hS1_sq : S₁ ^ 2 ≠ 4) (hS2_sq : S₂ ^ 2 ≠ 4)
    (hr1_add : rP1 + rM1 = S₁) (hr1_mul : rP1 * rM1 = 1)
    (hr2_add : rP2 + rM2 = S₂) (hr2_mul : rP2 * rM2 = 1) :
    rP1 ≠ 0 ∧ rM1 ≠ 0 ∧ rP2 ≠ 0 ∧ rM2 ≠ 0 ∧
      Function.Injective ![rP1, rM1, rP2, rM2] := by
  have hne_pair : ∀ {S a b : K}, S ^ 2 ≠ 4 → a + b = S → a * b = 1 → a ≠ b := by
    intro S a b hsq hadd hmul hab
    apply hsq
    calc S ^ 2 = (a + b) ^ 2 := by rw [hadd]
      _ = 4 * (a * b) + (a - b) ^ 2 := by ring
      _ = 4 := by rw [hmul, hab, sub_self, zero_pow two_ne_zero, mul_one, add_zero]
  have hne1 := hne_pair hS1_sq hr1_add hr1_mul
  have hne2 := hne_pair hS2_sq hr2_add hr2_mul
  have hinvP1 := eq_inv_of_mul_eq_one_right hr1_mul
  have hinvM1 := eq_inv_of_mul_eq_one_left hr1_mul
  have hinvP2 := eq_inv_of_mul_eq_one_right hr2_mul
  have hinvM2 := eq_inv_of_mul_eq_one_left hr2_mul
  have hc11 : rP1 ≠ rP2 := fun h ↦ hS_ne <| by rw [← hr1_add, ← hr2_add, hinvP1, hinvP2, h]
  have hc12 : rP1 ≠ rM2 := fun h ↦ hS_ne <| by
    rw [← hr1_add, ← hr2_add, hinvP1, hinvM2, h, add_comm]
  have hc21 : rM1 ≠ rP2 := fun h ↦ hS_ne <| by
    rw [← hr1_add, ← hr2_add, hinvM1, hinvP2, h, add_comm]
  have hc22 : rM1 ≠ rM2 := fun h ↦ hS_ne <| by rw [← hr1_add, ← hr2_add, hinvM1, hinvM2, h]
  refine ⟨left_ne_zero_of_mul_eq_one hr1_mul, right_ne_zero_of_mul_eq_one hr1_mul,
    left_ne_zero_of_mul_eq_one hr2_mul, right_ne_zero_of_mul_eq_one hr2_mul, ?_⟩
  clear hinvP1 hinvM1 hinvP2 hinvM2 hr1_add hr1_mul hr2_add hr2_mul hS_ne hS1_sq hS2_sq
  have hne1' := hne1.symm; have hne2' := hne2.symm
  have hc11' := hc11.symm; have hc12' := hc12.symm
  have hc21' := hc21.symm; have hc22' := hc22.symm
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Pairwise distinctness of the four non-degenerate characteristic roots as an injective
4-tuple. -/
theorem charRoots_injective {S₁ S₂ rP1 rM1 rP2 rM2 : K}
    (hS_ne : S₁ ≠ S₂) (hS1_sq : S₁ ^ 2 ≠ 4) (hS2_sq : S₂ ^ 2 ≠ 4)
    (hr1_add : rP1 + rM1 = S₁) (hr1_mul : rP1 * rM1 = 1)
    (hr2_add : rP2 + rM2 = S₂) (hr2_mul : rP2 * rM2 = 1) :
    Function.Injective ![rP1, rM1, rP2, rM2] :=
  (charRoots_ne_zero_and_injective hS_ne hS1_sq hS2_sq hr1_add hr1_mul hr2_add hr2_mul).2.2.2.2

/-- General non-degenerate exponential basis expansion over an arbitrary field `K`: any
`IsSymTetranacci ζ η` sequence has a unique linear combination in the four distinct exponential
modes `rP1^j, rM1^j, rP2^j, rM2^j`. -/
theorem IsSymTetranacci.existsUnique_exp_form {ζ η S₁ S₂ rP1 rM1 rP2 rM2 : K} {ξ : ℤ → K}
    (hξ : IsSymTetranacci ζ η ξ) (hS_add : S₁ + S₂ = η) (hS_mul : S₁ * S₂ = -(ζ + 2))
    (hS_ne : S₁ ≠ S₂) (hS1_sq : S₁ ^ 2 ≠ 4) (hS2_sq : S₂ ^ 2 ≠ 4)
    (hr1_add : rP1 + rM1 = S₁) (hr1_mul : rP1 * rM1 = 1)
    (hr2_add : rP2 + rM2 = S₂) (hr2_mul : rP2 * rM2 = 1) :
    ∃! c : K × K × K × K, ∀ j : ℤ,
      ξ j = c.1 * rP1 ^ j + c.2.1 * rM1 ^ j + c.2.2.1 * rP2 ^ j + c.2.2.2 * rM2 ^ j := by
  obtain ⟨hS1_ev, hS2_ev⟩ := vieta_quad_roots_eval hS_add hS_mul
  obtain ⟨_, _, hsolP1, hsolM1⟩ := isSymTetranacci_zpow_of_quad_pair hS1_ev hr1_add hr1_mul
  obtain ⟨_, _, hsolP2, hsolM2⟩ := isSymTetranacci_zpow_of_quad_pair hS2_ev hr2_add hr2_mul
  let v : Fin 4 → K := ![rP1, rM1, rP2, rM2]
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.transpose (Matrix.vandermonde v)
  have hM_det : M.det ≠ 0 := by
    dsimp only [M]; rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr
      (charRoots_injective hS_ne hS1_sq hS2_sq hr1_add hr1_mul hr2_add hr2_mul)
  have hM_unit : IsUnit M := by rw [Matrix.isUnit_iff_isUnit_det]; exact Ne.isUnit hM_det
  let b : Fin 4 → K := fun m ↦ ξ (m : ℤ)
  let w : Fin 4 → K := Matrix.mulVec M⁻¹ b
  have hMw : Matrix.mulVec M w = b := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hM_det), Matrix.one_mulVec]
  have hcomb_eval : ∀ (d : Fin 4 → K) (m : Fin 4),
      Matrix.mulVec M d m = d 0 * rP1 ^ (m : ℤ) + d 1 * rM1 ^ (m : ℤ) +
        d 2 * rP2 ^ (m : ℤ) + d 3 * rM2 ^ (m : ℤ) := fun d m ↦ by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Fin.sum_univ_four, Fin.isValue, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zpow_natCast]
    ring
  have hsol_comb : ∀ d : Fin 4 → K, IsSymTetranacci ζ η
      (fun j : ℤ ↦ d 0 * rP1 ^ j + d 1 * rM1 ^ j + d 2 * rP2 ^ j + d 3 * rM2 ^ j) := by
    intro d
    have hall := (((hsolP1.smul (d 0)).add (hsolM1.smul (d 1))).add
      (hsolP2.smul (d 2))).add (hsolM2.smul (d 3))
    have heq : ((((d 0 • fun j : ℤ ↦ rP1 ^ j) + d 1 • fun j : ℤ ↦ rM1 ^ j) +
        d 2 • fun j : ℤ ↦ rP2 ^ j) + d 3 • fun j : ℤ ↦ rM2 ^ j) =
        fun j : ℤ ↦ d 0 * rP1 ^ j + d 1 * rM1 ^ j + d 2 * rP2 ^ j + d 3 * rM2 ^ j := by
      funext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
    rwa [← heq]
  refine ⟨(w 0, w 1, w 2, w 3), ?_, ?_⟩
  · intro j
    refine hξ.eq_of_eq_four_consec (hsol_comb w) 0 (fun m ↦ ?_) j
    have hm := congr_fun hMw m; rw [hcomb_eval w m] at hm; simpa [b] using hm.symm
  · rintro ⟨a, b', c', d'⟩ hc
    let w' : Fin 4 → K := ![a, b', c', d']
    have hMw' : Matrix.mulVec M w' = b := by
      ext m; rw [hcomb_eval w' m]; simpa [b, w'] using (hc (m : ℤ)).symm
    have heq_w : w' = w := Matrix.mulVec_injective_iff_isUnit.mpr hM_unit (hMw'.trans hMw.symm)
    refine Prod.ext (by simpa [w'] using congr_fun heq_w 0)
      (Prod.ext (by simpa [w'] using congr_fun heq_w 1)
      (Prod.ext (by simpa [w'] using congr_fun heq_w 2)
        (by simpa [w'] using congr_fun heq_w 3)))

end FieldExponential

section ComplexWave

private theorem exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat,
      show 2 * (Complex.log z / 2) = Complex.log z by ring, Complex.exp_log hz]

private theorem exists_mul_add_one_complex (S : ℂ) :
    ∃ rP rM : ℂ, rP + rM = S ∧ rP * rM = 1 := by
  obtain ⟨w, hw⟩ := exists_sq_eq_complex (S ^ 2 - 4)
  exact ⟨(S + w) / 2, (S - w) / 2, by ring, by linear_combination -hw / 4⟩

/-- Surjectivity of `θ ↦ 2 * Complex.cos θ` on `ℂ`: every `S : ℂ` can be written as
`2 * Complex.cos θ` for an explicit complex wavevector `θ` obtained via `Complex.log`. -/
theorem exists_two_cos_eq_complex (S : ℂ) : ∃ θ : ℂ, 2 * Complex.cos θ = S := by
  obtain ⟨rP, rM, hadd, hmul⟩ := exists_mul_add_one_complex S
  have hrP : rP ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hrM : rM = rP⁻¹ := eq_inv_of_mul_eq_one_right hmul
  refine ⟨-Complex.I * Complex.log rP, ?_⟩
  rw [Complex.two_cos]
  have e1 : (-Complex.I * Complex.log rP) * Complex.I = Complex.log rP := by
    calc (-Complex.I * Complex.log rP) * Complex.I
        = -(Complex.I * Complex.I) * Complex.log rP := by ring
      _ = Complex.log rP := by simp [Complex.I_mul_I]
  have e2 : -(-Complex.I * Complex.log rP) * Complex.I = -Complex.log rP := by
    rw [show -(-Complex.I * Complex.log rP) * Complex.I =
        -((-Complex.I * Complex.log rP) * Complex.I) by ring, e1]
  rw [e1, e2, Complex.exp_neg, Complex.exp_log hrP, ← hrM, hadd]

private theorem two_cos_exp_pair (θ : ℂ) :
    Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) = 2 * Complex.cos θ ∧
      Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 :=
  ⟨by rw [Complex.two_cos]; congr 2 <;> ring,
    by rw [← Complex.exp_add, show Complex.I * θ + -Complex.I * θ = 0 by ring, Complex.exp_zero]⟩

/-- Plane-wave expansion over `ℂ` for any pair of wavevectors `θ₁, θ₂` satisfying
`2 * Complex.cos θ₁ = S₁` and `2 * Complex.cos θ₂ = S₂` in the non-degenerate regime. -/
theorem IsSymTetranacci.existsUnique_wave_of_two_cos {ζ η S₁ S₂ θ₁ θ₂ : ℂ} {ξ : ℤ → ℂ}
    (hξ : IsSymTetranacci ζ η ξ) (hS_add : S₁ + S₂ = η) (hS_mul : S₁ * S₂ = -(ζ + 2))
    (hS_ne : S₁ ≠ S₂) (hS1_ne2 : S₁ ≠ 2) (hS1_ne_neg2 : S₁ ≠ -2)
    (hS2_ne2 : S₂ ≠ 2) (hS2_ne_neg2 : S₂ ≠ -2)
    (hcos1 : 2 * Complex.cos θ₁ = S₁) (hcos2 : 2 * Complex.cos θ₂ = S₂) :
    ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ j : ℤ,
      ξ j = c.1 * Complex.exp (Complex.I * θ₁ * (j : ℂ)) +
          c.2.1 * Complex.exp (-Complex.I * θ₁ * (j : ℂ)) +
          c.2.2.1 * Complex.exp (Complex.I * θ₂ * (j : ℂ)) +
          c.2.2.2 * Complex.exp (-Complex.I * θ₂ * (j : ℂ)) := by
  have hsq_ne : ∀ {S : ℂ}, S ≠ 2 → S ≠ -2 → S ^ 2 ≠ 4 := fun {S} h2 hn2 h ↦ by
    rcases mul_eq_zero.mp (show (S - 2) * (S + 2) = 0 by linear_combination h) with h' | h'
    · exact h2 (sub_eq_zero.mp h')
    · exact hn2 (eq_neg_of_add_eq_zero_left h')
  obtain ⟨hr1_add, hr1_mul⟩ := two_cos_exp_pair θ₁
  obtain ⟨hr2_add, hr2_mul⟩ := two_cos_exp_pair θ₂
  rw [hcos1] at hr1_add; rw [hcos2] at hr2_add
  have hexp := hξ.existsUnique_exp_form hS_add hS_mul hS_ne
    (hsq_ne hS1_ne2 hS1_ne_neg2) (hsq_ne hS2_ne2 hS2_ne_neg2)
    hr1_add hr1_mul hr2_add hr2_mul
  have hpow : ∀ (z : ℂ) (k : ℤ), Complex.exp z ^ k = Complex.exp (z * (k : ℂ)) := fun z k ↦ by
    rw [← Complex.exp_int_mul, mul_comm]
  simpa only [hpow] using hexp

/-- Complex plane-wave representation for any non-degenerate symmetric Tetranacci sequence over
`ℂ`, asserting the existence of complex wavevectors `θ₁, θ₂` with `2 * cos θ_l = S_l` and unique
modal amplitudes. -/
theorem IsSymTetranacci.exists_wave_form {ζ η S₁ S₂ : ℂ} {ξ : ℤ → ℂ}
    (hξ : IsSymTetranacci ζ η ξ) (hS_add : S₁ + S₂ = η) (hS_mul : S₁ * S₂ = -(ζ + 2))
    (hS_ne : S₁ ≠ S₂) (hS1_ne2 : S₁ ≠ 2) (hS1_ne_neg2 : S₁ ≠ -2)
    (hS2_ne2 : S₂ ≠ 2) (hS2_ne_neg2 : S₂ ≠ -2) :
    ∃ θ₁ θ₂ : ℂ, 2 * Complex.cos θ₁ = S₁ ∧ 2 * Complex.cos θ₂ = S₂ ∧
      ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ j : ℤ,
        ξ j = c.1 * Complex.exp (Complex.I * θ₁ * (j : ℂ)) +
            c.2.1 * Complex.exp (-Complex.I * θ₁ * (j : ℂ)) +
            c.2.2.1 * Complex.exp (Complex.I * θ₂ * (j : ℂ)) +
            c.2.2.2 * Complex.exp (-Complex.I * θ₂ * (j : ℂ)) := by
  obtain ⟨θ₁, hcos1⟩ := exists_two_cos_eq_complex S₁
  obtain ⟨θ₂, hcos2⟩ := exists_two_cos_eq_complex S₂
  exact ⟨θ₁, θ₂, hcos1, hcos2, hξ.existsUnique_wave_of_two_cos hS_add hS_mul hS_ne
    hS1_ne2 hS1_ne_neg2 hS2_ne2 hS2_ne_neg2 hcos1 hcos2⟩

/-- Existence of non-degenerate characteristic parameters `S₁, S₂` and wavevectors `θ₁, θ₂`
from parameter conditions on `ζ, η : ℂ` alone. -/
theorem IsSymTetranacci.exists_wave_form_of_params {ζ η : ℂ} {ξ : ℤ → ℂ}
    (hξ : IsSymTetranacci ζ η ξ)
    (hdisc : η ^ 2 + 4 * (ζ + 2) ≠ 0) (hp2 : 2 - 2 * η - ζ ≠ 0) (hm2 : 2 + 2 * η - ζ ≠ 0) :
    ∃ S₁ S₂ θ₁ θ₂ : ℂ,
      S₁ + S₂ = η ∧ S₁ * S₂ = -(ζ + 2) ∧
        2 * Complex.cos θ₁ = S₁ ∧ 2 * Complex.cos θ₂ = S₂ ∧
        ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ j : ℤ,
          ξ j = c.1 * Complex.exp (Complex.I * θ₁ * (j : ℂ)) +
              c.2.1 * Complex.exp (-Complex.I * θ₁ * (j : ℂ)) +
              c.2.2.1 * Complex.exp (Complex.I * θ₂ * (j : ℂ)) +
              c.2.2.2 * Complex.exp (-Complex.I * θ₂ * (j : ℂ)) := by
  obtain ⟨w, hw⟩ := exists_sq_eq_complex (η ^ 2 + 4 * (ζ + 2))
  let S₁ : ℂ := (η + w) / 2
  let S₂ : ℂ := (η - w) / 2
  have hadd : S₁ + S₂ = η := by dsimp [S₁, S₂]; ring
  have hmul : S₁ * S₂ = -(ζ + 2) := by dsimp [S₁, S₂]; linear_combination -hw / 4
  have hne : S₁ ≠ S₂ := fun h ↦ hdisc <| by
    have hw0 : w = 0 := by dsimp [S₁, S₂] at h; linear_combination h
    rw [← hw, hw0, zero_pow two_ne_zero]
  obtain ⟨_, hfp, hfm⟩ := vieta_quad_factors hadd hmul
  have hS1_ne2 : S₁ ≠ 2 := fun h ↦ hp2 <| by rw [← hfp, h, sub_self, zero_mul]
  have hS2_ne2 : S₂ ≠ 2 := fun h ↦ hp2 <| by rw [← hfp, h, sub_self, mul_zero]
  have hS1_neg2 : S₁ ≠ -2 := fun h ↦ hm2 <| by rw [← hfm, h, neg_add_cancel, zero_mul]
  have hS2_neg2 : S₂ ≠ -2 := fun h ↦ hm2 <| by rw [← hfm, h, neg_add_cancel, mul_zero]
  obtain ⟨θ₁, θ₂, hcos1, hcos2, huniq⟩ := hξ.exists_wave_form hadd hmul hne
    hS1_ne2 hS1_neg2 hS2_ne2 hS2_neg2
  exact ⟨S₁, S₂, θ₁, θ₂, hadd, hmul, hcos1, hcos2, huniq⟩

end ComplexWave

end ExponentialAndWaveForm

end Papers.arxiv_2208_10527
