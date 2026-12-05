module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Exponential
   automorphisms and a problem of Mycielski", arXiv:2209.01027,
   https://arxiv.org/abs/2209.01027. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Automorphisms and Rational Values

This module formalizes Section 1 of Melvyn B. Nathanson, *Exponential automorphisms and a problem
of Mycielski* (`arXiv:2209.01027`, lines 194–300):

1. **Definition (`IsExponentialAutomorphism`)**: an additive function `α : ℂ → ℂ` commuting with
   the complex exponential (`α (z₁ + z₂) = α z₁ + α z₂` and
   `α (Complex.exp z) = Complex.exp (α z)`).
2. **Canonical examples**: the identity `id : ℂ → ℂ` and complex conjugation `starRingEnd ℂ` are
   exponential automorphisms and fix both `Real.log 2` and positive real `k`-th roots `2 ^ (1 / k)`.
3. **Fixation on `ℚ`**: every exponential automorphism fixes `0`, `1`, `ℕ`, `ℤ`, and `ℚ` pointwise.
4. **Action on logarithms of positive rationals**: for every exponential automorphism `α` and
   every positive rational `t : ℚ`, there is an integer `n : ℤ` such that
   `α (Real.log (t : ℝ)) = Real.log (t : ℝ) + 2 * Real.pi * n * Complex.I`, in particular for
   `t = 2`.

## Main declarations

- `Papers.arxiv_2209_01027.IsExponentialAutomorphism`: predicate defining exponential
  automorphisms of `ℂ`.
- `Papers.arxiv_2209_01027.isExponentialAutomorphism_id`,
  `Papers.arxiv_2209_01027.isExponentialAutomorphism_conj`: canonical examples (`id` and
  complex conjugation).
- `Papers.arxiv_2209_01027.IsExponentialAutomorphism.map_ratCast`: every exponential automorphism
  restricts to the identity on `ℚ`.
- `Papers.arxiv_2209_01027.IsExponentialAutomorphism.exists_int_map_log_ratCast`,
  `Papers.arxiv_2209_01027.IsExponentialAutomorphism.exists_int_map_log_two`: behavior on real
  logarithms of positive rationals and `Real.log 2`.

## Source correspondence

- Equations `\eqref{condition1}`–`\eqref{condition2}` (`main.tex:214-220`):
  `IsExponentialAutomorphism`.
- Examples (`main.tex:222-233`): `isExponentialAutomorphism_id`, `isExponentialAutomorphism_conj`,
  `id_mycielski_values`, `conj_mycielski_values`.
- Theorem `\ref{Myc:theorem:Q}` (`main.tex:236-273`): `IsExponentialAutomorphism.map_ratCast`.
- Theorem `\ref{Myc:theorem:ln-2}` (`main.tex:276-298`):
  `IsExponentialAutomorphism.exists_int_map_log_ratCast`,
  `IsExponentialAutomorphism.exists_int_map_log_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01027

/-- An exponential automorphism of `ℂ` is an additive function `α : ℂ → ℂ` satisfying
`α (z₁ + z₂) = α z₁ + α z₂` and `α (Complex.exp z) = Complex.exp (α z)` for all `z, z₁, z₂ : ℂ`. -/
def IsExponentialAutomorphism (α : ℂ → ℂ) : Prop :=
  (∀ z₁ z₂ : ℂ, α (z₁ + z₂) = α z₁ + α z₂) ∧
    (∀ z : ℂ, α (Complex.exp z) = Complex.exp (α z))

/-- Characterization of `IsExponentialAutomorphism` in terms of additivity and exponential
commutation. -/
@[simp, grind =]
theorem isExponentialAutomorphism_iff (α : ℂ → ℂ) :
    IsExponentialAutomorphism α ↔
      (∀ z₁ z₂ : ℂ, α (z₁ + z₂) = α z₁ + α z₂) ∧
        (∀ z : ℂ, α (Complex.exp z) = Complex.exp (α z)) :=
  Iff.rfl

/-- An exponential automorphism preserves addition. -/
theorem IsExponentialAutomorphism.map_add {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (z₁ z₂ : ℂ) : α (z₁ + z₂) = α z₁ + α z₂ :=
  hα.1 z₁ z₂

/-- An exponential automorphism commutes with `Complex.exp`. -/
theorem IsExponentialAutomorphism.map_exp {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (z : ℂ) : α (Complex.exp z) = Complex.exp (α z) :=
  hα.2 z

/-- The identity function `id : ℂ → ℂ` is an exponential automorphism. -/
theorem isExponentialAutomorphism_id : IsExponentialAutomorphism id :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complex conjugation `starRingEnd ℂ : ℂ → ℂ` is an exponential automorphism. -/
theorem isExponentialAutomorphism_conj : IsExponentialAutomorphism (starRingEnd ℂ) :=
  ⟨fun z₁ z₂ ↦ map_add (starRingEnd ℂ) z₁ z₂, fun z ↦ (Complex.exp_conj z).symm⟩

/-- The identity function fixes both `Real.log 2` and `(2 : ℝ) ^ ((1 : ℝ) / k)`. -/
theorem id_mycielski_values (k : ℕ) :
    id ((Real.log 2 : ℝ) : ℂ) = (Real.log 2 : ℝ) ∧
      id (((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) = ((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) :=
  ⟨rfl, rfl⟩

/-- Complex conjugation fixes both `Real.log 2` and `(2 : ℝ) ^ ((1 : ℝ) / k)` since both are
real numbers. -/
theorem conj_mycielski_values (k : ℕ) :
    starRingEnd ℂ ((Real.log 2 : ℝ) : ℂ) = (Real.log 2 : ℝ) ∧
      starRingEnd ℂ (((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) = ((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) :=
  ⟨Complex.conj_ofReal _, Complex.conj_ofReal _⟩

/-- Every exponential automorphism maps `0` to `0`. -/
theorem IsExponentialAutomorphism.map_zero {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α) :
    α 0 = 0 := by
  have h1 : α 1 = α 1 + α 0 := by
    calc
      α 1 = α (1 + 0) := by rw [add_zero]
      _ = α 1 + α 0 := hα.map_add 1 0
  exact left_eq_add.mp h1

/-- Every exponential automorphism maps `1` to `1`, via `α 1 = α (exp 0) = exp (α 0) = 1`. -/
theorem IsExponentialAutomorphism.map_one {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α) :
    α 1 = 1 := by
  calc
    α 1 = α (Complex.exp 0) := by rw [Complex.exp_zero]
    _ = Complex.exp (α 0) := hα.map_exp 0
    _ = Complex.exp 0 := by rw [hα.map_zero]
    _ = 1 := Complex.exp_zero

/-- Every exponential automorphism commutes with natural number scalar multiplication. -/
theorem IsExponentialAutomorphism.map_nsmul {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (n : ℕ) (z : ℂ) : α (n • z) = n • α z := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact hα.map_zero
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, hα.map_add, ih]

/-- Every exponential automorphism fixes every natural number `m : ℕ`. -/
theorem IsExponentialAutomorphism.map_natCast {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (m : ℕ) : α m = m := by
  calc
    α m = α (m • (1 : ℂ)) := by rw [nsmul_eq_mul, mul_one]
    _ = m • α 1 := hα.map_nsmul m 1
    _ = m • (1 : ℂ) := by rw [hα.map_one]
    _ = m := by rw [nsmul_eq_mul, mul_one]

/-- Every exponential automorphism preserves negation. -/
theorem IsExponentialAutomorphism.map_neg {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (z : ℂ) : α (-z) = -α z := by
  have h0 : α z + α (-z) = 0 := by
    calc
      α z + α (-z) = α (z + -z) := (hα.map_add z (-z)).symm
      _ = α 0 := by rw [add_neg_cancel]
      _ = 0 := hα.map_zero
  exact eq_neg_of_add_eq_zero_right h0

/-- Every exponential automorphism fixes every integer `m : ℤ`. -/
theorem IsExponentialAutomorphism.map_intCast {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (m : ℤ) : α m = m := by
  cases m with
  | ofNat n =>
    simpa using hα.map_natCast n
  | negSucc n =>
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [hα.map_neg, hα.map_add, hα.map_natCast, hα.map_one]

/-- Every exponential automorphism fixes every rational number `t : ℚ` (`\ref{Myc:theorem:Q}`). -/
theorem IsExponentialAutomorphism.map_ratCast {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (t : ℚ) : α t = t := by
  have hden : (t.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have hmul : (t.den : ℂ) * (t : ℂ) = (t.num : ℂ) := by
    exact_mod_cast Rat.den_mul_eq_num t
  have hnsmul : α (t.den • (t : ℂ)) = (t.num : ℂ) := by
    rw [nsmul_eq_mul, hmul, hα.map_intCast]
  rw [hα.map_nsmul, nsmul_eq_mul] at hnsmul
  exact mul_left_cancel₀ hden (hnsmul.trans hmul.symm)

/-- For every exponential automorphism `α` and positive rational `t : ℚ`, there is an integer `n`
such that `α (Real.log (t : ℝ)) = Real.log (t : ℝ) + 2 * Real.pi * n * Complex.I`
(`\ref{Myc:theorem:ln-2}`). -/
theorem IsExponentialAutomorphism.exists_int_map_log_ratCast {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) {t : ℚ} (ht : 0 < t) :
    ∃ n : ℤ, α (Real.log (t : ℝ)) = Real.log (t : ℝ) + 2 * Real.pi * n * Complex.I := by
  have htR : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht
  have hexp_log : Complex.exp ((Real.log (t : ℝ) : ℝ) : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log htR, Complex.ofReal_ratCast]
  have hexp_eq : Complex.exp (α (Real.log (t : ℝ))) =
      Complex.exp ((Real.log (t : ℝ) : ℝ) : ℂ) := by
    calc
      Complex.exp (α (Real.log (t : ℝ))) = α (Complex.exp (Real.log (t : ℝ))) :=
        (hα.map_exp _).symm
      _ = α (t : ℂ) := by rw [hexp_log]
      _ = (t : ℂ) := hα.map_ratCast t
      _ = Complex.exp ((Real.log (t : ℝ) : ℝ) : ℂ) := hexp_log.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨n, ?_⟩
  rw [hn]
  ring

/-- Specializing to `t = 2`, every exponential automorphism satisfies
`α (Real.log 2) = Real.log 2 + 2 * Real.pi * n * Complex.I` for some integer `n : ℤ`. -/
theorem IsExponentialAutomorphism.exists_int_map_log_two {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) :
    ∃ n : ℤ, α (Real.log 2) = Real.log 2 + 2 * Real.pi * n * Complex.I := by
  simpa using hα.exists_int_map_log_ratCast (by norm_num : (0 : ℚ) < 2)

end Papers.arxiv_2209_01027
