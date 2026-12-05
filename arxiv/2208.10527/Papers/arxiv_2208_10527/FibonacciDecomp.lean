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

public import Papers.arxiv_2208_10527.BasicIdentities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Symmetric Tetranacci Polynomials: Fibonacci Decomposition and Degenerate Regimes

Formalizes the Fibonacci decomposition of symmetric Tetranacci sequences over commutative rings,
fields, `ℝ`, and `ℂ`: the `η = 0` decoupling limit, hidden two-term recurrences and a
counterexample showing non-equivalence, Binet/trigonometric/hyperbolic/degenerate closed forms for
`genFibPoly`, polynomial-times-Fibonacci and polynomial-times-exponential degenerate solutions,
and the three-case decomposition of `basicTetranacci` and general `IsSymTetranacci` sequences.

## Main declarations

- `isSymTetranacci_zero_iff_even_odd`, `genFibPoly_isSymTetranacci`,
  `exists_symTetranacci_not_twoTermRec`: decoupling at `η = 0`, inclusion of generalized Fibonacci
  polynomials, and non-equivalence counterexample.
- `genFibPoly_table2`, `genFibPoly_eq_binet`, `genFibPoly_eq_degenerate`,
  `genFibPoly_two_mul_complex_cos`, `genFibPoly_two_mul_real_cos`,
  `genFibPoly_two_mul_complex_cosh`, `genFibPoly_two_mul_real_cosh`: closed forms of `genFibPoly`.
- `intCast_mul_genFibPoly_isSymTetranacci_iff`, `intCast_sq_mul_genFibPoly_isSymTetranacci_iff`,
  `intCast_mul_zpow_isSymTetranacci_of_double_root`,
  `intCast_cube_mul_zpow_isSymTetranacci_of_quad_root`: polynomial-weighted degenerate solutions.
- `basicTetranacci_neg_two_eq_of_{ne,double,quad}`, `IsSymTetranacci.eq_genFibPoly_of_ne`,
  `IsSymTetranacci.eq_sin_wave_of_two_cos`,
  `basicTetranacci_{neg_one,zero,one}_eq_of_{double,quad}`: closed-form Fibonacci decompositions
  across all root-multiplicity regimes.

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`):
  Section `section: Fibonacci decomposition` (Theorems 3.1–3.2, Lemma 3.1, Propositions 2–4,
  Table 2, eqs. (26)–(42)), Appendix `appendix: degenerated roots` (Prop. 5, eqs. (A.1)–(A.7)),
  and Appendix `appendix: Formulae of T-1,.., T_1 for degenerate roots` (eqs. (B.1)–(B.6)).

## Formalization Notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2208_10527

section TwoTermRecurrence

variable {R : Type*} [CommRing R]

private theorem genFibPoly_add_two (S : R) (j : ℤ) :
    genFibPoly S (j + 2) = S * genFibPoly S (j + 1) - genFibPoly S j := by
  have h := genFibPoly_add_one S (j + 1)
  rwa [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h

private theorem genFibPoly_sub_one (S : R) (j : ℤ) :
    genFibPoly S (j - 1) = S * genFibPoly S j - genFibPoly S (j + 1) := by
  linear_combination genFibPoly_add_one S j

/-- Two solutions of `u (j + 1) = S * u j - u (j - 1)` agreeing at `a` and `a + 1` agree on
all of `ℤ`. -/
theorem twoTermRec_eq_of_eq_two_consec {S : R} {u₁ u₂ : ℤ → R}
    (h₁ : ∀ j : ℤ, u₁ (j + 1) = S * u₁ j - u₁ (j - 1))
    (h₂ : ∀ j : ℤ, u₂ (j + 1) = S * u₂ j - u₂ (j - 1)) (a : ℤ)
    (ha0 : u₁ a = u₂ a) (ha1 : u₁ (a + 1) = u₂ (a + 1)) : ∀ j : ℤ, u₁ j = u₂ j := by
  have hfwd : ∀ n : ℕ, u₁ (a + n) = u₂ (a + n) := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simpa using ‹_›
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      have i1 := ih (m + 1) (by omega); have i0 := ih m (by omega); push_cast at i1 i0 ⊢
      rw [← add_assoc] at i1
      rw [show a + (m + 2 : ℤ) = a + m + 1 + 1 by ring, h₁ (a + m + 1), h₂ (a + m + 1),
        show a + (m : ℤ) + 1 - 1 = a + m by ring, i1, i0]
  have hbwd : ∀ n : ℕ, u₁ (a + 1 - n) = u₂ (a + 1 - n) := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · simpa using ha1
      · simpa [add_sub_cancel_right] using ha0
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      have d1 := h₁ (a - m); have d2 := h₂ (a - m)
      have i1 := ih (m + 1) (by omega); have i0 := ih m (by omega); push_cast at i1 i0 ⊢
      rw [show a + 1 - (m + 1 : ℤ) = a - m by ring] at i1
      rw [show a + 1 - ((m : ℤ) + 2) = a - m - 1 by ring,
        show u₁ (a - m - 1) = S * u₁ (a - m) - u₁ (a - m + 1) by linear_combination d1,
        show u₂ (a - m - 1) = S * u₂ (a - m) - u₂ (a - m + 1) by linear_combination d2,
        show a - (m : ℤ) + 1 = a + 1 - m by ring, i1, i0]
  intro j; rcases le_or_gt a j with haj | haj
  · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr haj)
    rw [show j = a + n by omega]; exact hfwd n
  · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (by omega : j ≤ a + 1))
    rw [show j = a + 1 - n by omega]; exact hbwd n

/-- Every solution of `u (j + 1) = S * u j - u (j - 1)` expands in `genFibPoly S` via `u 0`
and `u (-1)`. -/
theorem twoTermRec_eq_genFibPoly {S : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1)) (j : ℤ) :
    u j = u 0 * genFibPoly S (j + 1) - u (-1) * genFibPoly S j := by
  refine twoTermRec_eq_of_eq_two_consec hu
    (u₂ := fun k ↦ u 0 * genFibPoly S (k + 1) - u (-1) * genFibPoly S k) (fun k ↦ ?_)
    (-1) (by simp) (by simp) j
  rw [show k + 1 + 1 = k + 2 by ring, show k - 1 + 1 = k by ring]
  linear_combination u 0 * genFibPoly_add_two S k - u (-1) * genFibPoly_add_one S k

/-- Every solution of `u (j + 1) = S * u j - u (j - 1)` expands in `genFibPoly S` via `u 0`
and `u 1`. -/
theorem twoTermRec_eq_genFibPoly_zero_one {S : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1)) (j : ℤ) :
    u j = u 1 * genFibPoly S j - u 0 * genFibPoly S (j - 1) := by
  have hu0 := hu 0; rw [zero_add, zero_sub] at hu0
  linear_combination twoTermRec_eq_genFibPoly hu j + u 0 * genFibPoly_add_one S j -
    genFibPoly S j * hu0

/-- When `η = 0`, the even subsequence `l ↦ ξ (2 * l)` satisfies the two-term recurrence. -/
theorem IsSymTetranacci.even_twoTermRec_of_eta_zero {ζ : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ 0 ξ) (l : ℤ) :
    ξ (2 * (l + 1)) = ζ * ξ (2 * l) - ξ (2 * (l - 1)) := by
  rw [show 2 * (l + 1) = 2 * l + 2 by ring, show 2 * (l - 1) = 2 * l - 2 by ring]
  linear_combination (isSymTetranacci_iff ζ 0 ξ).mp h (2 * l)

/-- When `η = 0`, the odd subsequence `l ↦ ξ (2 * l + 1)` satisfies the two-term recurrence. -/
theorem IsSymTetranacci.odd_twoTermRec_of_eta_zero {ζ : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ 0 ξ) (l : ℤ) :
    ξ (2 * (l + 1) + 1) = ζ * ξ (2 * l + 1) - ξ (2 * (l - 1) + 1) := by
  rw [show 2 * (l + 1) + 1 = (2 * l + 1) + 2 by ring,
    show 2 * (l - 1) + 1 = (2 * l + 1) - 2 by ring]
  linear_combination (isSymTetranacci_iff ζ 0 ξ).mp h (2 * l + 1)

/-- `IsSymTetranacci ζ 0 ξ` holds iff the even and odd subsequences obey the two-term
recurrence with parameter `ζ`. -/
theorem isSymTetranacci_zero_iff_even_odd (ζ : R) (ξ : ℤ → R) :
    IsSymTetranacci ζ 0 ξ ↔
      (∀ l : ℤ, ξ (2 * (l + 1)) = ζ * ξ (2 * l) - ξ (2 * (l - 1))) ∧
      (∀ l : ℤ, ξ (2 * (l + 1) + 1) = ζ * ξ (2 * l + 1) - ξ (2 * (l - 1) + 1)) := by
  refine ⟨fun h ↦ ⟨h.even_twoTermRec_of_eta_zero, h.odd_twoTermRec_of_eta_zero⟩, ?_⟩
  rintro ⟨heven, hodd⟩; rw [isSymTetranacci_iff]; intro j
  rcases Int.even_or_odd' j with ⟨l, rfl | rfl⟩
  · have hl := heven l
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, show 2 * (l - 1) = 2 * l - 2 by ring] at hl
    linear_combination hl
  · have hl := hodd l
    rw [show 2 * (l + 1) + 1 = (2 * l + 1) + 2 by ring,
      show 2 * (l - 1) + 1 = (2 * l + 1) - 2 by ring] at hl; linear_combination hl

/-- Explicit `genFibPoly` expression for the even-index subsequence when `η = 0`. -/
theorem IsSymTetranacci.even_eq_genFibPoly_of_eta_zero {ζ : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ 0 ξ) (l : ℤ) :
    ξ (2 * l) = ξ 0 * genFibPoly ζ (l + 1) - ξ (-2) * genFibPoly ζ l := by
  simpa using twoTermRec_eq_genFibPoly (u := fun k ↦ ξ (2 * k)) h.even_twoTermRec_of_eta_zero l

/-- Explicit `genFibPoly` expression for the odd-index subsequence when `η = 0`. -/
theorem IsSymTetranacci.odd_eq_genFibPoly_of_eta_zero {ζ : R} {ξ : ℤ → R}
    (h : IsSymTetranacci ζ 0 ξ) (l : ℤ) :
    ξ (2 * l + 1) = ξ 1 * genFibPoly ζ (l + 1) - ξ (-1) * genFibPoly ζ l := by
  simpa using twoTermRec_eq_genFibPoly (u := fun k ↦ ξ (2 * k + 1)) h.odd_twoTermRec_of_eta_zero l

end TwoTermRecurrence

section HiddenFibonacci

variable {R : Type*} [CommRing R]

/-- Algebraic residual identity reducing the symmetric Tetranacci operator on any solution of
`u (j + 1) = x * u j + y * u (j - 1)`. -/
theorem twoTermRec_symTetranacci_residual {x y ζ η : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = x * u j + y * u (j - 1)) (j : ℤ) :
    u (j + 2) - ζ * u j + u (j - 2) - η * (u (j + 1) + u (j - 1)) =
      (x ^ 2 + y - η * x - ζ) * u j - ((η * y + η - x * y) * u (j - 1) - u (j - 2)) := by
  have h1 := hu (j + 1); rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h1
  linear_combination h1 + (x - η) * hu j

/-- Compatibility identity when a symmetric Tetranacci sequence obeys a two-term recurrence. -/
theorem IsSymTetranacci.twoTermRec_coeff_identity {x y ζ η : R} {u : ℤ → R}
    (hTet : IsSymTetranacci ζ η u)
    (hu : ∀ j : ℤ, u (j + 1) = x * u j + y * u (j - 1)) (j : ℤ) :
    (x ^ 2 + y - η * x - ζ) * u j = (η * y + η - x * y) * u (j - 1) - u (j - 2) := by
  linear_combination -twoTermRec_symTetranacci_residual (ζ := ζ) (η := η) hu j +
    (isSymTetranacci_iff ζ η u).mp hTet j

/-- Any solution of `u (j + 1) = S * u j - u (j - 1)` with `S ^ 2 - η * S - ζ - 2 = 0`
satisfies `IsSymTetranacci ζ η`. -/
theorem isSymTetranacci_of_twoTermRec {ζ η S : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1))
    (hS : S ^ 2 - η * S - ζ - 2 = 0) : IsSymTetranacci ζ η u := by
  rw [isSymTetranacci_iff]; intro j
  have hres := twoTermRec_symTetranacci_residual (x := S) (y := -1) (ζ := ζ) (η := η)
    (fun k ↦ by simpa [sub_eq_add_neg, neg_one_mul] using hu k) j
  have hm1 := hu (j - 1); rw [show j - 1 + 1 = j by ring, show j - 1 - 1 = j - 2 by ring] at hm1
  linear_combination hres + u j * hS + hm1

/-- `genFibPoly S` satisfies `IsSymTetranacci ζ η` whenever `S ^ 2 - η * S - ζ - 2 = 0`. -/
theorem genFibPoly_isSymTetranacci {ζ η : R} (S : R)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) : IsSymTetranacci ζ η (genFibPoly S) :=
  isSymTetranacci_of_twoTermRec (genFibPoly_add_one S) hS

/-- Vieta roots `S₁ + S₂ = η`, `S₁ * S₂ = -(ζ + 2)` yield `IsSymTetranacci ζ η` for both
`genFibPoly S₁` and `genFibPoly S₂`. -/
theorem genFibPoly_isSymTetranacci_of_vieta {ζ η S₁ S₂ : R}
    (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) :
    IsSymTetranacci ζ η (genFibPoly S₁) ∧ IsSymTetranacci ζ η (genFibPoly S₂) :=
  let ⟨h1, h2⟩ := vieta_quad_roots_eval hadd hmul
  ⟨genFibPoly_isSymTetranacci S₁ h1, genFibPoly_isSymTetranacci S₂ h2⟩

/-- Normalized `symTetranacci ζ η gNeg2 (-1) 0 1` satisfies a two-term recurrence iff `-gNeg2`
solves `S ^ 2 - η * S - ζ - 2 = 0`. -/
theorem symTetranacci_norm_twoTermRec_iff (ζ η gNeg2 : R) :
    (∃ S : R, ∀ j : ℤ,
      symTetranacci ζ η gNeg2 (-1) 0 1 (j + 1) =
        S * symTetranacci ζ η gNeg2 (-1) 0 1 j -
          symTetranacci ζ η gNeg2 (-1) 0 1 (j - 1)) ↔
      (-gNeg2) ^ 2 - η * (-gNeg2) - ζ - 2 = 0 := by
  constructor
  · rintro ⟨S, hS⟩
    have hm1 := hS (-1); have h2 := hS 2
    simp only [neg_add_cancel, symTetranacci_zero, symTetranacci_neg_one,
      show (-1 : ℤ) - 1 = -2 by ring, symTetranacci_neg_two] at hm1
    rw [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring,
      symTetranacci_three, symTetranacci_two, symTetranacci_one] at h2
    rw [show S = -gNeg2 by linear_combination hm1] at h2; linear_combination -h2
  · intro hquad; refine ⟨-gNeg2, fun j ↦ ?_⟩
    have heq : ∀ k : ℤ, symTetranacci ζ η gNeg2 (-1) 0 1 k = genFibPoly (-gNeg2) k :=
      (symTetranacci_isSymTetranacci ζ η gNeg2 (-1) 0 1).eq_of_eq_init
        (genFibPoly_isSymTetranacci (-gNeg2) hquad) (by simp) (by simp) (by simp) (by simp)
    rw [heq (j + 1), heq j, heq (j - 1), genFibPoly_add_one]

/-- Counterexample showing non-equivalence: perturbing `genFibPoly (1 : ℤ) (-2) = -1` to `0`
yields a symmetric Tetranacci sequence for `ζ = -1, η = 0` obeying no two-term recurrence. -/
theorem exists_symTetranacci_not_twoTermRec :
    let ξ : ℤ → ℤ := symTetranacci (-1 : ℤ) 0 0 (-1) 0 1
    IsSymTetranacci (-1 : ℤ) 0 ξ ∧
      ¬ ∃ S : ℤ, ∀ j : ℤ, ξ (j + 1) = S * ξ j - ξ (j - 1) := by
  refine ⟨symTetranacci_isSymTetranacci (-1) 0 0 (-1) 0 1, ?_⟩
  rw [symTetranacci_norm_twoTermRec_iff]; decide

end HiddenFibonacci

section CommRingForms

variable {R : Type*} [CommRing R]

/-- Initial values of `genFibPoly S j` for `j ∈ {-3, -2, -1, 0, 1, 2, 3}`. -/
theorem genFibPoly_table2 (S : R) :
    genFibPoly S (-3) = -(S ^ 2 - 1) ∧ genFibPoly S (-2) = -S ∧
      genFibPoly S (-1) = -1 ∧ genFibPoly S 0 = 0 ∧ genFibPoly S 1 = 1 ∧
      genFibPoly S 2 = S ∧ genFibPoly S 3 = S ^ 2 - 1 :=
  ⟨genFibPoly_neg_three S, genFibPoly_neg_two S, genFibPoly_neg_one S, genFibPoly_zero S,
    genFibPoly_one S, genFibPoly_two S, genFibPoly_three S⟩

/-- Denominator-free Binet identity for `genFibPoly` at nonnegative indices. -/
theorem mul_genFibPoly_eq_pow_sub {S rP rM : R} (hr_add : rP + rM = S) (hr_mul : rP * rM = 1)
    (n : ℕ) : (rP - rM) * genFibPoly S (n : ℤ) = rP ^ n - rM ^ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases lt_or_ge n 2 with hn | hn
  · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hrec := genFibPoly_add_two S (m : ℤ)
    have ihm1 := ih (m + 1) (by omega); have ihm0 := ih m (by omega)
    push_cast at hrec ihm1 ihm0 ⊢
    linear_combination (rP - rM) * hrec + S * ihm1 - ihm0 -
      (rP ^ (m + 1) - rM ^ (m + 1)) * hr_add + (rP ^ m - rM ^ m) * hr_mul

/-- Denominator-free Binet identity for `genFibPoly` at nonpositive indices. -/
theorem mul_genFibPoly_neg_eq_pow_sub {S rP rM : R} (hr_add : rP + rM = S) (hr_mul : rP * rM = 1)
    (n : ℕ) : (rP - rM) * genFibPoly S (-(n : ℤ)) = rM ^ n - rP ^ n := by
  rw [genFibPoly_neg, mul_neg, mul_genFibPoly_eq_pow_sub hr_add hr_mul n, neg_sub]

/-- Distinctness of reciprocal roots `rP, rM` over an integral domain iff `S ^ 2 ≠ 4`. -/
theorem ne_iff_sq_ne_four_of_pair [IsDomain R] {S rP rM : R} (hr_add : rP + rM = S)
    (hr_mul : rP * rM = 1) : rP ≠ rM ↔ S ^ 2 ≠ 4 := by
  have hsq : (rP - rM) ^ 2 = S ^ 2 - 4 := by linear_combination (rP + rM + S) * hr_add - 4 * hr_mul
  rw [ne_eq, ← sub_eq_zero, ← sq_eq_zero_iff, hsq, sub_eq_zero]

/-- Explicit parity formula for `genFibPoly (-2)` over a commutative ring. -/
theorem genFibPoly_eval_neg_two_eq (j : ℤ) :
    genFibPoly (-2 : R) j = (j : R) * ((j + 1).negOnePow : R) := by
  rw [genFibPoly_eval_neg_two, mul_comm,
    show (j - 1).negOnePow = (j + 1).negOnePow from (Int.negOnePow_eq_iff _ _).mpr ⟨-1, by ring⟩]

end CommRingForms

section FieldForms

variable {K : Type*} [Field K]

/-- Denominator-free two-sided Binet identity over an arbitrary field. -/
theorem mul_genFibPoly_eq_zpow_sub {S rP rM : K} (hr_add : rP + rM = S) (hr_mul : rP * rM = 1)
    (j : ℤ) : (rP - rM) * genFibPoly S j = rP ^ j - rM ^ j := by
  rcases le_or_gt (0 : ℤ) j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simpa only [zpow_natCast] using mul_genFibPoly_eq_pow_sub hr_add hr_mul n
  · obtain ⟨n, _⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -j)
    rw [show j = -(n : ℤ) by omega, mul_genFibPoly_neg_eq_pow_sub hr_add hr_mul n, zpow_neg,
      zpow_neg, ← inv_zpow, ← inv_zpow, (eq_inv_of_mul_eq_one_right hr_mul).symm,
      (eq_inv_of_mul_eq_one_left hr_mul).symm, zpow_natCast, zpow_natCast]

/-- Binet closed form for `genFibPoly S j` over an arbitrary field when `rP ≠ rM`. -/
theorem genFibPoly_eq_binet {S rP rM : K} (hr_add : rP + rM = S) (hr_mul : rP * rM = 1)
    (hr_ne : rP ≠ rM) (j : ℤ) : genFibPoly S j = (rP ^ j - rM ^ j) / (rP - rM) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hr_ne)
    ((mul_comm _ _).trans (mul_genFibPoly_eq_zpow_sub hr_add hr_mul j))

private theorem intCast_negOnePow_eq_neg_one_zpow (k : ℤ) :
    ((k.negOnePow : ℤ) : K) = (-1 : K) ^ k := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp [Int.negOnePow_two_mul, zpow_mul]
  · simp [Int.negOnePow_add, Int.negOnePow_two_mul, zpow_add₀, zpow_mul]

/-- Degenerate closed form `genFibPoly S j = j * (S / 2) ^ (j + 1)` for `S = ±2` when
`(2 : K) ≠ 0`. -/
theorem genFibPoly_eq_degenerate {S : K} (h2 : (2 : K) ≠ 0) (hS : S = 2 ∨ S = -2) (j : ℤ) :
    genFibPoly S j = (j : K) * (S / 2) ^ (j + 1) := by
  rcases hS with rfl | rfl
  · rw [genFibPoly_eval_two, div_self h2, one_zpow, mul_one]
  · rw [genFibPoly_eval_neg_two_eq, neg_div, div_self h2, ← intCast_negOnePow_eq_neg_one_zpow]

/-- Degenerate closed form from `S ^ 2 = 4` when `(2 : K) ≠ 0`. -/
theorem genFibPoly_eq_degenerate_of_sq {S : K} (h2 : (2 : K) ≠ 0) (hS4 : S ^ 2 = 4) (j : ℤ) :
    genFibPoly S j = (j : K) * (S / 2) ^ (j + 1) :=
  genFibPoly_eq_degenerate h2 (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hS4]; norm_num)) j

end FieldForms

section TrigAndHyperbolicForms

/-- Trigonometric product identity for `genFibPoly (2 * Complex.cos θ)` over `ℂ`. -/
theorem genFibPoly_two_mul_complex_cos_mul_sin (θ : ℂ) (j : ℤ) :
    genFibPoly (2 * Complex.cos θ) j * Complex.sin θ = Complex.sin ((j : ℂ) * θ) := by
  have h := Polynomial.Chebyshev.S_two_mul_complex_cos θ (j - 1)
  rw [genFibPoly_def]; rwa [show ((j - 1 : ℤ) : ℂ) + 1 = (j : ℂ) by push_cast; ring] at h

/-- Trigonometric closed form for `genFibPoly (2 * Complex.cos θ)` when `Complex.sin θ ≠ 0`. -/
theorem genFibPoly_two_mul_complex_cos {θ : ℂ} (hsin : Complex.sin θ ≠ 0) (j : ℤ) :
    genFibPoly (2 * Complex.cos θ) j = Complex.sin ((j : ℂ) * θ) / Complex.sin θ :=
  eq_div_of_mul_eq hsin (genFibPoly_two_mul_complex_cos_mul_sin θ j)

/-- Trigonometric product identity for `genFibPoly (2 * Real.cos θ)` over `ℝ`. -/
theorem genFibPoly_two_mul_real_cos_mul_sin (θ : ℝ) (j : ℤ) :
    genFibPoly (2 * Real.cos θ) j * Real.sin θ = Real.sin ((j : ℝ) * θ) := by
  have h := Polynomial.Chebyshev.S_two_mul_real_cos θ (j - 1)
  rw [genFibPoly_def]; rwa [show ((j - 1 : ℤ) : ℝ) + 1 = (j : ℝ) by push_cast; ring] at h

/-- Trigonometric closed form for `genFibPoly (2 * Real.cos θ)` when `Real.sin θ ≠ 0`. -/
theorem genFibPoly_two_mul_real_cos {θ : ℝ} (hsin : Real.sin θ ≠ 0) (j : ℤ) :
    genFibPoly (2 * Real.cos θ) j = Real.sin ((j : ℝ) * θ) / Real.sin θ :=
  eq_div_of_mul_eq hsin (genFibPoly_two_mul_real_cos_mul_sin θ j)

/-- Hyperbolic product identity for `genFibPoly (2 * Complex.cosh θ)` over `ℂ`. -/
theorem genFibPoly_two_mul_complex_cosh_mul_sinh (θ : ℂ) (j : ℤ) :
    genFibPoly (2 * Complex.cosh θ) j * Complex.sinh θ = Complex.sinh ((j : ℂ) * θ) := by
  have h := Polynomial.Chebyshev.S_two_mul_complex_cosh θ (j - 1)
  rw [genFibPoly_def]; rwa [show ((j - 1 : ℤ) : ℂ) + 1 = (j : ℂ) by push_cast; ring] at h

/-- Hyperbolic closed form for `genFibPoly (2 * Complex.cosh θ)` when `Complex.sinh θ ≠ 0`. -/
theorem genFibPoly_two_mul_complex_cosh {θ : ℂ} (hsinh : Complex.sinh θ ≠ 0) (j : ℤ) :
    genFibPoly (2 * Complex.cosh θ) j = Complex.sinh ((j : ℂ) * θ) / Complex.sinh θ :=
  eq_div_of_mul_eq hsinh (genFibPoly_two_mul_complex_cosh_mul_sinh θ j)

/-- Hyperbolic product identity for `genFibPoly (2 * Real.cosh θ)` over `ℝ`. -/
theorem genFibPoly_two_mul_real_cosh_mul_sinh (θ : ℝ) (j : ℤ) :
    genFibPoly (2 * Real.cosh θ) j * Real.sinh θ = Real.sinh ((j : ℝ) * θ) := by
  have h := Polynomial.Chebyshev.S_two_mul_real_cosh θ (j - 1)
  rw [genFibPoly_def]; rwa [show ((j - 1 : ℤ) : ℝ) + 1 = (j : ℝ) by push_cast; ring] at h

/-- Hyperbolic closed form for `genFibPoly (2 * Real.cosh θ)` when `Real.sinh θ ≠ 0`. -/
theorem genFibPoly_two_mul_real_cosh {θ : ℝ} (hsinh : Real.sinh θ ≠ 0) (j : ℤ) :
    genFibPoly (2 * Real.cosh θ) j = Real.sinh ((j : ℝ) * θ) / Real.sinh θ :=
  eq_div_of_mul_eq hsinh (genFibPoly_two_mul_real_cosh_mul_sinh θ j)

end TrigAndHyperbolicForms

section RingDegenerate

variable {R : Type*} [CommRing R]

private theorem twoTermRec_first_diff_identity {S η : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1)) (hη : 2 * S = η) (j : ℤ) :
    2 * (u (j + 2) - u (j - 2)) - η * (u (j + 1) - u (j - 1)) = 0 := by
  have h1 := hu (j + 1); have hm1 := hu (j - 1)
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h1
  rw [show j - 1 + 1 = j by ring, show j - 1 - 1 = j - 2 by ring] at hm1
  linear_combination 2 * h1 - 2 * hm1 + (u (j + 1) - u (j - 1)) * hη

private theorem twoTermRec_second_diff_identity {S η : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1)) (hη : 2 * S = η) (j : ℤ) :
    4 * u (j + 2) + 4 * u (j - 2) - η * (u (j + 1) + u (j - 1)) = 2 * (S ^ 2 - 4) * u j := by
  have h1 := hu (j + 1); have hm1 := hu (j - 1)
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h1
  rw [show j - 1 + 1 = j by ring, show j - 1 - 1 = j - 2 by ring] at hm1
  linear_combination 4 * h1 + 4 * hm1 + 2 * S * hu j + (u (j + 1) + u (j - 1)) * hη

/-- In the double-root regime (`2 * S = η`, `S ^ 2 - η * S - ζ - 2 = 0`), `j ↦ j * u j`
satisfies `IsSymTetranacci ζ η` for every two-term solution `u`. -/
theorem intCast_mul_isSymTetranacci_of_twoTermRec {ζ η S : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1))
    (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : R) * u j) := by
  have htet := (isSymTetranacci_iff ζ η u).mp (isSymTetranacci_of_twoTermRec hu hS)
  rw [isSymTetranacci_iff]; intro j
  push_cast; linear_combination (j : R) * htet j + twoTermRec_first_diff_identity hu hη j

/-- In the quadruple-root regime (`S ^ 2 = 4`), `j ↦ j ^ 2 * u j` satisfies
`IsSymTetranacci ζ η` for every two-term solution `u`. -/
theorem intCast_sq_mul_isSymTetranacci_of_twoTermRec {ζ η S : R} {u : ℤ → R}
    (hu : ∀ j : ℤ, u (j + 1) = S * u j - u (j - 1))
    (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : R) ^ 2 * u j) := by
  have htet := (isSymTetranacci_iff ζ η u).mp (isSymTetranacci_of_twoTermRec hu hS)
  rw [isSymTetranacci_iff]; intro j; push_cast
  linear_combination (j : R) ^ 2 * htet j + 2 * (j : R) * twoTermRec_first_diff_identity hu hη j +
    twoTermRec_second_diff_identity hu hη j + 2 * u j * hS4

/-- For a double root `S`, `j ↦ j * genFibPoly S j` satisfies `IsSymTetranacci ζ η`. -/
theorem intCast_mul_genFibPoly_isSymTetranacci {ζ η S : R}
    (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : R) * genFibPoly S j) :=
  intCast_mul_isSymTetranacci_of_twoTermRec (genFibPoly_add_one S) hη hS

/-- For a quadruple root `S` (`S ^ 2 = 4`), `j ↦ j ^ 2 * genFibPoly S j` satisfies
`IsSymTetranacci ζ η`. -/
theorem intCast_sq_mul_genFibPoly_isSymTetranacci {ζ η S : R}
    (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : R) ^ 2 * genFibPoly S j) :=
  intCast_sq_mul_isSymTetranacci_of_twoTermRec (genFibPoly_add_one S) hη hS hS4

end RingDegenerate

section FieldDegenerateAndAppendixA

variable {K : Type*} [Field K]

/-- Over a field of characteristic not `2`, `j ↦ j * genFibPoly S j` satisfies
`IsSymTetranacci ζ η` iff `2 * S = η`. -/
theorem intCast_mul_genFibPoly_isSymTetranacci_iff {ζ η S : K} (h2 : (2 : K) ≠ 0)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : K) * genFibPoly S j) ↔ 2 * S = η := by
  refine ⟨fun h ↦ ?_, fun hη ↦ intCast_mul_genFibPoly_isSymTetranacci hη hS⟩
  have h0 := (isSymTetranacci_iff ζ η _).mp h 0
  simp only [zero_add, zero_sub, Int.cast_ofNat, Int.cast_zero, zero_mul, mul_zero,
    Int.cast_one, Int.cast_neg, genFibPoly_two, genFibPoly_neg_two, genFibPoly_one,
    genFibPoly_neg_one, one_mul] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0)).resolve_left h2)

/-- Over a field of characteristic not `2` with `2 * S = η`, `j ↦ j ^ 2 * genFibPoly S j`
satisfies `IsSymTetranacci ζ η` iff `S ^ 2 = 4`. -/
theorem intCast_sq_mul_genFibPoly_isSymTetranacci_iff {ζ η S : K} (h2 : (2 : K) ≠ 0)
    (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : K) ^ 2 * genFibPoly S j) ↔ S ^ 2 = 4 := by
  refine ⟨fun h ↦ ?_, fun hS4 ↦ intCast_sq_mul_genFibPoly_isSymTetranacci hη hS hS4⟩
  have h1 := (isSymTetranacci_iff ζ η _).mp h 1
  have htet := (isSymTetranacci_iff ζ η _).mp (genFibPoly_isSymTetranacci S hS) 1
  have hdiff1 := twoTermRec_first_diff_identity (genFibPoly_add_one S) hη 1
  have hdiff2 := twoTermRec_second_diff_identity (genFibPoly_add_one S) hη 1
  rw [genFibPoly_one] at hdiff2
  simp only [show (1 : ℤ) + 2 = 3 by ring, show (1 : ℤ) - 2 = -1 by ring,
    show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) - 1 = 0 by ring,
    Int.cast_ofNat, Int.cast_one, Int.cast_neg, Int.cast_zero] at h1 htet hdiff1 hdiff2
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination h1 - htet - 2 * hdiff1 - hdiff2)).resolve_left h2)

private theorem zpow_twoTermRec {r S : K} (hr : r ≠ 0) (hrS : r + r⁻¹ = S) (j : ℤ) :
    r ^ (j + 1) = S * r ^ j - r ^ (j - 1) := by
  rw [zpow_add₀ hr, zpow_one, zpow_sub₀ hr, zpow_one]; linear_combination r ^ j * hrS

/-- For nonzero `r` with `r + r⁻¹ = S` and `S ^ 2 - η * S - ζ - 2 = 0`, `j ↦ r ^ j` satisfies
`IsSymTetranacci ζ η`. -/
theorem zpow_isSymTetranacci_of_double_root {ζ η S r : K} (hr : r ≠ 0) (hrS : r + r⁻¹ = S)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) : IsSymTetranacci ζ η (fun j : ℤ ↦ r ^ j) :=
  (isSymTetranacci_zpow_iff_quad ζ η r hr).mpr (by rw [hrS]; exact hS)

/-- In the double-root regime (`2 * S = η`), `j ↦ j * r ^ j` satisfies `IsSymTetranacci ζ η`. -/
theorem intCast_mul_zpow_isSymTetranacci_of_double_root {ζ η S r : K} (hr : r ≠ 0)
    (hrS : r + r⁻¹ = S) (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : K) * r ^ j) :=
  intCast_mul_isSymTetranacci_of_twoTermRec (zpow_twoTermRec hr hrS) hη hS

/-- When `r ≠ 0`, `r + r⁻¹ = S`, and `S ^ 2 = 4`, then `r ^ 2 = 1` and `2 * r = S`. -/
theorem sq_eq_one_of_add_inv_sq_eq_four {S r : K} (hr : r ≠ 0) (hrS : r + r⁻¹ = S)
    (hS4 : S ^ 2 = 4) : r ^ 2 = 1 ∧ 2 * r = S := by
  have hr_inv : r = r⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linear_combination (r + r⁻¹ + S) * hrS - 4 * mul_inv_cancel₀ hr + hS4))
  exact ⟨by rw [sq, ← mul_inv_cancel₀ hr]; congr 1, by linear_combination hrS + hr_inv⟩

/-- In the quadruple-root regime (`2 * S = η`, `S ^ 2 = 4`), `j ↦ j ^ 2 * r ^ j` satisfies
`IsSymTetranacci ζ η`. -/
theorem intCast_sq_mul_zpow_isSymTetranacci_of_quad_root {ζ η S r : K} (hr : r ≠ 0)
    (hrS : r + r⁻¹ = S) (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : K) ^ 2 * r ^ j) :=
  intCast_sq_mul_isSymTetranacci_of_twoTermRec (zpow_twoTermRec hr hrS) hη hS hS4

/-- In the quadruple-root regime (`2 * S = η`, `S ^ 2 = 4`), `j ↦ j ^ 3 * r ^ j` also satisfies
`IsSymTetranacci ζ η`. -/
theorem intCast_cube_mul_zpow_isSymTetranacci_of_quad_root {ζ η S r : K} (hr : r ≠ 0)
    (hrS : r + r⁻¹ = S) (hη : 2 * S = η) (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) :
    IsSymTetranacci ζ η (fun j : ℤ ↦ (j : K) ^ 3 * r ^ j) := by
  have h0 := (isSymTetranacci_iff ζ η _).mp (zpow_isSymTetranacci_of_double_root hr hrS hS)
  have h1 := twoTermRec_first_diff_identity (zpow_twoTermRec hr hrS) hη
  have h2 := twoTermRec_second_diff_identity (zpow_twoTermRec hr hrS) hη
  obtain ⟨hr2, _⟩ := sq_eq_one_of_add_inv_sq_eq_four hr hrS hS4
  have hr2z : r ^ (2 : ℤ) = 1 := by exact_mod_cast hr2
  rw [isSymTetranacci_iff]; intro j
  have hconst : 8 * r ^ (j + 2) - 8 * r ^ (j - 2) - η * (r ^ (j + 1) - r ^ (j - 1)) = 0 := by
    have hp2 : r ^ (j + 2) = r ^ (j - 2) := by
      rw [zpow_add₀ hr, zpow_sub₀ hr, hr2z, mul_one, div_one]
    have hp1 : r ^ (j + 1) = r ^ (j - 1) := by
      rw [zpow_add₀ hr, zpow_sub₀ hr, zpow_one, div_eq_mul_inv]; congr 1
      rw [← one_mul r⁻¹, ← hr2, sq, mul_assoc, mul_inv_cancel₀ hr, mul_one]
    rw [hp2, hp1, sub_self, sub_self, mul_zero, sub_zero]
  push_cast; linear_combination (j : K) ^ 3 * h0 j + 3 * (j : K) ^ 2 * h1 j +
    3 * (j : K) * h2 j + 6 * (j : K) * r ^ j * hS4 + hconst

end FieldDegenerateAndAppendixA

section RingDecomp

variable {R : Type*} [CommRing R]

/-- Denominator-free Fibonacci decomposition of `T_{-2}` in the distinct-root regime. -/
theorem sub_mul_basicTetranacci_neg_two {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (j : ℤ) :
    (S₁ - S₂) * basicTetranacci ζ η (-2) j = genFibPoly S₂ j - genFibPoly S₁ j := by
  obtain ⟨hfib1, hfib2⟩ := genFibPoly_isSymTetranacci_of_vieta hadd hmul
  refine ((basicTetranacci_isSymTetranacci ζ η (-2)).smul (S₁ - S₂)).eq_of_eq_init
    (hfib2.sub hfib1) (by simp; ring) (by simp) (by simp) (by simp) j

/-- Denominator-free Fibonacci decomposition of `T_{-2}` in the double-root regime. -/
theorem sq_sub_four_mul_basicTetranacci_neg_two {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (j : ℤ) :
    (S ^ 2 - 4) * basicTetranacci ζ η (-2) j =
      (1 - (j : R)) * genFibPoly S (j + 1) + (1 + (j : R)) * genFibPoly S (j - 1) := by
  have hfib := genFibPoly_isSymTetranacci S hS
  have hjfib := intCast_mul_genFibPoly_isSymTetranacci hη hS
  have hrhs : IsSymTetranacci ζ η (fun k : ℤ ↦
      (1 - (k : R)) * genFibPoly S (k + 1) + (1 + (k : R)) * genFibPoly S (k - 1)) := by
    convert (((hfib.shift 1).smul 2).sub (hjfib.shift 1)).add
      (((hfib.shift (-1)).smul 2).add (hjfib.shift (-1))) using 1
    funext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
    push_cast; ring
  refine ((basicTetranacci_isSymTetranacci ζ η (-2)).smul (S ^ 2 - 4)).eq_of_eq_init
    hrhs ?_ ?_ (by simp) (by simp) j
  · simp [show (-2 : ℤ) + 1 = -1 by ring, show (-2 : ℤ) - 1 = -3 by ring, genFibPoly_neg_three]
    ring
  · simp [show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) - 1 = -2 by ring]

/-- Denominator-free Fibonacci decomposition of `T_{-2}` in the quadruple-root regime. -/
theorem twelve_mul_basicTetranacci_neg_two {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (j : ℤ) :
    12 * basicTetranacci ζ η (-2) j = S * (1 - (j : R) ^ 2) * genFibPoly S j := by
  have hrhs : IsSymTetranacci ζ η (fun k : ℤ ↦ S * (1 - (k : R) ^ 2) * genFibPoly S k) := by
    convert ((genFibPoly_isSymTetranacci S hS).smul S).sub
      ((intCast_sq_mul_genFibPoly_isSymTetranacci hη hS hS4).smul S) using 1
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ((basicTetranacci_isSymTetranacci ζ η (-2)).smul (12 : R)).eq_of_eq_init
    hrhs ?_ (by simp) (by simp) (by simp) j
  simp only [Pi.smul_apply, smul_eq_mul, basicTetranacci_neg_two, ↓reduceIte, mul_one,
    Int.cast_neg, Int.cast_ofNat, genFibPoly_neg_two]; linear_combination -3 * hS4

/-- Alternative quadruple-root `T_{-2}` identity parameterized directly by `ζ = -6`. -/
theorem twelve_mul_basicTetranacci_neg_two_of_neg_six {ζ η S : R} (hη : 2 * S = η)
    (hS4 : S ^ 2 = 4) (hζ : ζ = -6) (j : ℤ) :
    12 * basicTetranacci ζ η (-2) j = S * (1 - (j : R) ^ 2) * genFibPoly S j :=
  twelve_mul_basicTetranacci_neg_two hη (by linear_combination -hS4 + S * hη - hζ) hS4 j

/-- Denominator-free closed form for `T_{-1}` in the distinct-root regime. -/
theorem sub_mul_basicTetranacci_neg_one {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (j : ℤ) :
    (S₁ - S₂) * basicTetranacci ζ η (-1) j =
      genFibPoly S₁ (j + 1) - genFibPoly S₂ (j + 1) +
        S₂ * genFibPoly S₁ j - S₁ * genFibPoly S₂ j := by
  have h1 := sub_mul_basicTetranacci_neg_two hadd hmul (j - 1)
  have h0 := sub_mul_basicTetranacci_neg_two hadd hmul j
  rw [basicTetranacci_neg_one_eq, mul_sub, mul_left_comm (S₁ - S₂) η, h1, h0, ← hadd,
    genFibPoly_sub_one S₁ j, genFibPoly_sub_one S₂ j]; ring

/-- Denominator-free closed form for `T_0` in the distinct-root regime. -/
theorem sub_mul_basicTetranacci_zero {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (j : ℤ) :
    (S₁ - S₂) * basicTetranacci ζ η 0 j =
      S₁ * genFibPoly S₂ (j + 1) - S₂ * genFibPoly S₁ (j + 1) +
        genFibPoly S₂ j - genFibPoly S₁ j := by
  have h1 := sub_mul_basicTetranacci_neg_two hadd hmul (j + 1)
  have h2 := sub_mul_basicTetranacci_neg_two hadd hmul (j + 2)
  rw [basicTetranacci_zero_eq, mul_sub, mul_left_comm (S₁ - S₂) η, h1, h2, ← hadd,
    genFibPoly_add_two S₁ j, genFibPoly_add_two S₂ j]; ring

/-- Denominator-free closed form for `T_1` in the distinct-root regime. -/
theorem sub_mul_basicTetranacci_one {ζ η S₁ S₂ : R} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (j : ℤ) :
    (S₁ - S₂) * basicTetranacci ζ η 1 j = genFibPoly S₁ (j + 1) - genFibPoly S₂ (j + 1) := by
  rw [basicTetranacci_one_eq, mul_neg, sub_mul_basicTetranacci_neg_two hadd hmul (j + 1), neg_sub]

/-- Denominator-free decomposition of an arbitrary symmetric Tetranacci sequence `ξ` into
`genFibPoly S₁` and `genFibPoly S₂`. -/
theorem IsSymTetranacci.sub_mul_eq_genFibPoly {ζ η S₁ S₂ : R} {ξ : ℤ → R}
    (hξ : IsSymTetranacci ζ η ξ) (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2)) (j : ℤ) :
    (S₁ - S₂) * ξ j =
      genFibPoly S₂ j * (ξ (-2) - S₁ * ξ (-1) + ξ 0) -
        genFibPoly S₁ j * (ξ (-2) - S₂ * ξ (-1) + ξ 0) +
        genFibPoly S₁ (j + 1) * (ξ (-1) - S₂ * ξ 0 + ξ 1) -
        genFibPoly S₂ (j + 1) * (ξ (-1) - S₁ * ξ 0 + ξ 1) := by
  linear_combination (S₁ - S₂) * hξ.eq_sum_basicTetranacci j +
    ξ (-2) * sub_mul_basicTetranacci_neg_two hadd hmul j +
    ξ (-1) * sub_mul_basicTetranacci_neg_one hadd hmul j +
    ξ 0 * sub_mul_basicTetranacci_zero hadd hmul j +
    ξ 1 * sub_mul_basicTetranacci_one hadd hmul j

/-- Denominator-free closed form for `T_{-1}` in the double-root regime. -/
theorem sq_sub_four_mul_basicTetranacci_neg_one {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (j : ℤ) :
    (S ^ 2 - 4) * basicTetranacci ζ η (-1) j =
      3 * (j : R) * genFibPoly S (j + 2) - ((j : R) + 2) * (S ^ 2 - 1) * genFibPoly S j := by
  have hm1 := sq_sub_four_mul_basicTetranacci_neg_two hη hS (j - 1)
  have h0 := sq_sub_four_mul_basicTetranacci_neg_two hη hS j
  have hs := genFibPoly_sub_one S (j - 1)
  rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring] at hs
  push_cast at hm1; rw [show j - 1 + 1 = j by ring, show j - 1 - 1 = j - 2 by ring] at hm1
  rw [basicTetranacci_neg_one_eq, mul_sub, mul_left_comm (S ^ 2 - 4) η, hm1, h0, ← hη,
    genFibPoly_add_two S j, hs, genFibPoly_sub_one S j]; ring

/-- Denominator-free closed form for `T_0` in the double-root regime. -/
theorem sq_sub_four_mul_basicTetranacci_zero {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (j : ℤ) :
    (S ^ 2 - 4) * basicTetranacci ζ η 0 j =
      2 * (S ^ 2 - 1) * ((j : R) + 2) * genFibPoly S (j + 1) -
        3 * ((j : R) + 1) * S * genFibPoly S (j + 2) := by
  have h1 := sq_sub_four_mul_basicTetranacci_neg_two hη hS (j + 1)
  have h2 := sq_sub_four_mul_basicTetranacci_neg_two hη hS (j + 2)
  have ha := genFibPoly_add_two S (j + 1)
  rw [show j + 1 + 2 = j + 3 by ring, show j + 1 + 1 = j + 2 by ring] at ha
  push_cast at h1 h2
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h1
  rw [show j + 2 + 1 = j + 3 by ring, show j + 2 - 1 = j + 1 by ring] at h2
  rw [basicTetranacci_zero_eq, mul_sub, mul_left_comm (S ^ 2 - 4) η, h1, h2, ← hη, ha,
    show genFibPoly S j = S * genFibPoly S (j + 1) - genFibPoly S (j + 2) by
      linear_combination genFibPoly_add_two S j]; ring

/-- Denominator-free closed form for `T_1` in the double-root regime. -/
theorem sq_sub_four_mul_basicTetranacci_one {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (j : ℤ) :
    (S ^ 2 - 4) * basicTetranacci ζ η 1 j =
      (j : R) * genFibPoly S (j + 2) - ((j : R) + 2) * genFibPoly S j := by
  have h1 := sq_sub_four_mul_basicTetranacci_neg_two hη hS (j + 1)
  push_cast at h1; rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h1
  rw [basicTetranacci_one_eq, mul_neg, h1]; ring

/-- Denominator-free closed form for `T_{-1}` in the quadruple-root regime. -/
theorem twelve_mul_basicTetranacci_neg_one {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (j : ℤ) :
    12 * basicTetranacci ζ η (-1) j =
      S * ((2 - (j : R)) * (j : R) * genFibPoly S (j - 1) +
        2 * S * ((j : R) ^ 2 - 1) * genFibPoly S j) := by
  have hm1 := twelve_mul_basicTetranacci_neg_two hη hS hS4 (j - 1)
  have h0 := twelve_mul_basicTetranacci_neg_two hη hS hS4 j
  push_cast at hm1
  rw [basicTetranacci_neg_one_eq, mul_sub, mul_left_comm (12 : R) η, hm1, h0, ← hη]; ring

/-- Denominator-free closed form for `T_0` in the quadruple-root regime. -/
theorem twelve_mul_basicTetranacci_zero {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (j : ℤ) :
    12 * basicTetranacci ζ η 0 j =
      S * ((3 + (j : R)) * (1 + (j : R)) * genFibPoly S (j + 2) -
        2 * S * ((j : R) + 2) * (j : R) * genFibPoly S (j + 1)) := by
  have h1 := twelve_mul_basicTetranacci_neg_two hη hS hS4 (j + 1)
  have h2 := twelve_mul_basicTetranacci_neg_two hη hS hS4 (j + 2)
  push_cast at h1 h2
  rw [basicTetranacci_zero_eq, mul_sub, mul_left_comm (12 : R) η, h1, h2, ← hη]; ring

/-- Denominator-free closed form for `T_1` in the quadruple-root regime. -/
theorem twelve_mul_basicTetranacci_one {ζ η S : R} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (j : ℤ) :
    12 * basicTetranacci ζ η 1 j = S * ((2 + (j : R)) * (j : R) * genFibPoly S (j + 1)) := by
  have h1 := twelve_mul_basicTetranacci_neg_two hη hS hS4 (j + 1)
  push_cast at h1; rw [basicTetranacci_one_eq, mul_neg, h1]; ring

end RingDecomp

section FieldDecomp

variable {K : Type*} [Field K]

private theorem eq_div_of_left_mul {a b c : K} (hc : c ≠ 0) (h : c * a = b) : a = b / c :=
  eq_div_of_mul_eq hc ((mul_comm _ _).trans h)

/-- Closed form for `T_{-2}(j)` in the distinct-root regime (`S₁ ≠ S₂`). -/
theorem basicTetranacci_neg_two_eq_of_ne {ζ η S₁ S₂ : K} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (hne : S₁ ≠ S₂) (j : ℤ) :
    basicTetranacci ζ η (-2) j = (genFibPoly S₂ j - genFibPoly S₁ j) / (S₁ - S₂) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hne) (sub_mul_basicTetranacci_neg_two hadd hmul j)

/-- Closed form for `T_{-2}(j)` in the double-root regime (`S₁ = S₂ = S`, `S ^ 2 ≠ 4`). -/
theorem basicTetranacci_neg_two_eq_of_double {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 ≠ 4) (j : ℤ) :
    basicTetranacci ζ η (-2) j =
      ((1 - (j : K)) * genFibPoly S (j + 1) + (1 + (j : K)) * genFibPoly S (j - 1)) /
        (S ^ 2 - 4) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hS4) (sq_sub_four_mul_basicTetranacci_neg_two hη hS j)

/-- Closed form for `T_{-2}(j)` in the quadruple-root regime (`S ^ 2 = 4`, `(12 : K) ≠ 0`). -/
theorem basicTetranacci_neg_two_eq_of_quad {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (h12 : (12 : K) ≠ 0) (j : ℤ) :
    basicTetranacci ζ η (-2) j = S * (1 - (j : K) ^ 2) * genFibPoly S j / 12 :=
  eq_div_of_left_mul h12 (twelve_mul_basicTetranacci_neg_two hη hS hS4 j)

/-- Closed form for `T_{-1}(j)` in the distinct-root regime (`S₁ ≠ S₂`). -/
theorem basicTetranacci_neg_one_eq_of_ne {ζ η S₁ S₂ : K} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (hne : S₁ ≠ S₂) (j : ℤ) :
    basicTetranacci ζ η (-1) j =
      (genFibPoly S₁ (j + 1) - genFibPoly S₂ (j + 1) +
        S₂ * genFibPoly S₁ j - S₁ * genFibPoly S₂ j) / (S₁ - S₂) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hne) (sub_mul_basicTetranacci_neg_one hadd hmul j)

/-- Closed form for `T_0(j)` in the distinct-root regime (`S₁ ≠ S₂`). -/
theorem basicTetranacci_zero_eq_of_ne {ζ η S₁ S₂ : K} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (hne : S₁ ≠ S₂) (j : ℤ) :
    basicTetranacci ζ η 0 j =
      (S₁ * genFibPoly S₂ (j + 1) - S₂ * genFibPoly S₁ (j + 1) +
        genFibPoly S₂ j - genFibPoly S₁ j) / (S₁ - S₂) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hne) (sub_mul_basicTetranacci_zero hadd hmul j)

/-- Closed form for `T_1(j)` in the distinct-root regime (`S₁ ≠ S₂`). -/
theorem basicTetranacci_one_eq_of_ne {ζ η S₁ S₂ : K} (hadd : S₁ + S₂ = η)
    (hmul : S₁ * S₂ = -(ζ + 2)) (hne : S₁ ≠ S₂) (j : ℤ) :
    basicTetranacci ζ η 1 j = (genFibPoly S₁ (j + 1) - genFibPoly S₂ (j + 1)) / (S₁ - S₂) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hne) (sub_mul_basicTetranacci_one hadd hmul j)

/-- Closed-form Fibonacci decomposition of an arbitrary symmetric Tetranacci sequence `ξ` when
`S₁ ≠ S₂`. -/
theorem IsSymTetranacci.eq_genFibPoly_of_ne {ζ η S₁ S₂ : K} {ξ : ℤ → K}
    (hξ : IsSymTetranacci ζ η ξ) (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2))
    (hne : S₁ ≠ S₂) (j : ℤ) :
    ξ j =
      genFibPoly S₂ j * ((ξ (-2) - S₁ * ξ (-1) + ξ 0) / (S₁ - S₂)) -
        genFibPoly S₁ j * ((ξ (-2) - S₂ * ξ (-1) + ξ 0) / (S₁ - S₂)) +
        genFibPoly S₁ (j + 1) * ((ξ (-1) - S₂ * ξ 0 + ξ 1) / (S₁ - S₂)) -
        genFibPoly S₂ (j + 1) * ((ξ (-1) - S₁ * ξ 0 + ξ 1) / (S₁ - S₂)) := by
  have hsub : S₁ - S₂ ≠ 0 := sub_ne_zero.mpr hne
  have hm := hξ.sub_mul_eq_genFibPoly hadd hmul j
  field_simp [hsub]; linear_combination hm

/-- Closed form for `T_{-1}(j)` in the double-root regime (`S₁ = S₂ = S`, `S ^ 2 ≠ 4`). -/
theorem basicTetranacci_neg_one_eq_of_double {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 ≠ 4) (j : ℤ) :
    basicTetranacci ζ η (-1) j =
      (3 * (j : K) * genFibPoly S (j + 2) - ((j : K) + 2) * (S ^ 2 - 1) * genFibPoly S j) /
        (S ^ 2 - 4) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hS4) (sq_sub_four_mul_basicTetranacci_neg_one hη hS j)

/-- Closed form for `T_0(j)` in the double-root regime (`S₁ = S₂ = S`, `S ^ 2 ≠ 4`). -/
theorem basicTetranacci_zero_eq_of_double {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 ≠ 4) (j : ℤ) :
    basicTetranacci ζ η 0 j =
      (2 * (S ^ 2 - 1) * ((j : K) + 2) * genFibPoly S (j + 1) -
        3 * ((j : K) + 1) * S * genFibPoly S (j + 2)) / (S ^ 2 - 4) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hS4) (sq_sub_four_mul_basicTetranacci_zero hη hS j)

/-- Closed form for `T_1(j)` in the double-root regime (`S₁ = S₂ = S`, `S ^ 2 ≠ 4`). -/
theorem basicTetranacci_one_eq_of_double {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 ≠ 4) (j : ℤ) :
    basicTetranacci ζ η 1 j =
      ((j : K) * genFibPoly S (j + 2) - ((j : K) + 2) * genFibPoly S j) / (S ^ 2 - 4) :=
  eq_div_of_left_mul (sub_ne_zero.mpr hS4) (sq_sub_four_mul_basicTetranacci_one hη hS j)

/-- Closed form for `T_{-1}(j)` in the quadruple-root regime (`S ^ 2 = 4`, `(12 : K) ≠ 0`). -/
theorem basicTetranacci_neg_one_eq_of_quad {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (h12 : (12 : K) ≠ 0) (j : ℤ) :
    basicTetranacci ζ η (-1) j =
      S * ((2 - (j : K)) * (j : K) * genFibPoly S (j - 1) +
        2 * S * ((j : K) ^ 2 - 1) * genFibPoly S j) / 12 :=
  eq_div_of_left_mul h12 (twelve_mul_basicTetranacci_neg_one hη hS hS4 j)

/-- Closed form for `T_0(j)` in the quadruple-root regime (`S ^ 2 = 4`, `(12 : K) ≠ 0`). -/
theorem basicTetranacci_zero_eq_of_quad {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (h12 : (12 : K) ≠ 0) (j : ℤ) :
    basicTetranacci ζ η 0 j =
      S * ((3 + (j : K)) * (1 + (j : K)) * genFibPoly S (j + 2) -
        2 * S * ((j : K) + 2) * (j : K) * genFibPoly S (j + 1)) / 12 :=
  eq_div_of_left_mul h12 (twelve_mul_basicTetranacci_zero hη hS hS4 j)

/-- Closed form for `T_1(j)` in the quadruple-root regime (`S ^ 2 = 4`, `(12 : K) ≠ 0`). -/
theorem basicTetranacci_one_eq_of_quad {ζ η S : K} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hS4 : S ^ 2 = 4) (h12 : (12 : K) ≠ 0) (j : ℤ) :
    basicTetranacci ζ η 1 j = S * ((2 + (j : K)) * (j : K) * genFibPoly S (j + 1)) / 12 :=
  eq_div_of_left_mul h12 (twelve_mul_basicTetranacci_one hη hS hS4 j)

end FieldDecomp

section StandingWaveForm

private theorem complex_sin_ne_zero_of_two_cos_sq_ne_four {θ : ℂ}
    (hsq : (2 * Complex.cos θ) ^ 2 ≠ 4) : Complex.sin θ ≠ 0 := by
  intro hsin; apply hsq
  have hid := Complex.sin_sq_add_cos_sq θ
  rw [hsin, zero_pow two_ne_zero, zero_add] at hid; linear_combination 4 * hid

/-- Polar factorization and moduli of `exp (±i θ)` for `θ = R + i I` (`R, I : ℝ`). -/
theorem complex_exp_polar_wave_mode (R I : ℝ) :
    Complex.exp (Complex.I * ((R : ℂ) + Complex.I * (I : ℂ))) =
        (Real.exp (-I) : ℂ) * Complex.exp (Complex.I * (R : ℂ)) ∧
      Complex.exp (-Complex.I * ((R : ℂ) + Complex.I * (I : ℂ))) =
        (Real.exp I : ℂ) * Complex.exp (-Complex.I * (R : ℂ)) ∧
      ‖Complex.exp (Complex.I * ((R : ℂ) + Complex.I * (I : ℂ)))‖ = Real.exp (-I) ∧
      ‖Complex.exp (-Complex.I * ((R : ℂ) + Complex.I * (I : ℂ)))‖ = Real.exp I := by
  have e1 :
      Complex.I * ((R : ℂ) + Complex.I * (I : ℂ)) = ((-I : ℝ) : ℂ) + Complex.I * (R : ℂ) := by
    push_cast; linear_combination (I : ℂ) * Complex.I_mul_I
  have e2 :
      -Complex.I * ((R : ℂ) + Complex.I * (I : ℂ)) = (I : ℂ) + (-Complex.I * (R : ℂ)) := by
    linear_combination -(I : ℂ) * Complex.I_mul_I
  exact ⟨by rw [e1, Complex.exp_add, Complex.ofReal_exp],
    by rw [e2, Complex.exp_add, Complex.ofReal_exp],
    by rw [Complex.norm_exp]; simp [mul_add], by rw [Complex.norm_exp]; simp [mul_add]⟩

/-- Standing-wave trigonometric form of the Fibonacci decomposition over `ℂ` for non-degenerate
parameters `2 * Complex.cos θ₁ = S₁` and `2 * Complex.cos θ₂ = S₂`. -/
theorem IsSymTetranacci.eq_sin_wave_of_two_cos {ζ η S₁ S₂ θ₁ θ₂ : ℂ} {ξ : ℤ → ℂ}
    (hξ : IsSymTetranacci ζ η ξ) (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2))
    (hne : S₁ ≠ S₂) (hS1_sq : S₁ ^ 2 ≠ 4) (hS2_sq : S₂ ^ 2 ≠ 4)
    (hcos1 : 2 * Complex.cos θ₁ = S₁) (hcos2 : 2 * Complex.cos θ₂ = S₂) (j : ℤ) :
    ξ j =
      (Complex.sin ((j : ℂ) * θ₂) / Complex.sin θ₂) *
          ((ξ (-2) - S₁ * ξ (-1) + ξ 0) / (S₁ - S₂)) -
        (Complex.sin ((j : ℂ) * θ₁) / Complex.sin θ₁) *
          ((ξ (-2) - S₂ * ξ (-1) + ξ 0) / (S₁ - S₂)) +
        (Complex.sin (((j + 1 : ℤ) : ℂ) * θ₁) / Complex.sin θ₁) *
          ((ξ (-1) - S₂ * ξ 0 + ξ 1) / (S₁ - S₂)) -
        (Complex.sin (((j + 1 : ℤ) : ℂ) * θ₂) / Complex.sin θ₂) *
          ((ξ (-1) - S₁ * ξ 0 + ξ 1) / (S₁ - S₂)) := by
  have hsin1 := complex_sin_ne_zero_of_two_cos_sq_ne_four (by rw [hcos1]; exact hS1_sq)
  have hsin2 := complex_sin_ne_zero_of_two_cos_sq_ne_four (by rw [hcos2]; exact hS2_sq)
  rw [hξ.eq_genFibPoly_of_ne hadd hmul hne j, ← hcos1, ← hcos2,
    genFibPoly_two_mul_complex_cos hsin1 j, genFibPoly_two_mul_complex_cos hsin2 j,
    genFibPoly_two_mul_complex_cos hsin1 (j + 1), genFibPoly_two_mul_complex_cos hsin2 (j + 1)]

end StandingWaveForm

end Papers.arxiv_2208_10527
